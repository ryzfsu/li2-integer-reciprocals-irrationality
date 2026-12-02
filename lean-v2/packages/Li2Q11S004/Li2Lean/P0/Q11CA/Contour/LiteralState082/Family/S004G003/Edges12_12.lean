/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G003.Coordinates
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
def q11EdgeS004G003082F03U : Rat := ((1231371483703162556709 : Rat) / 214953574453150205000)
def q11EdgeS004G003082F03LogArgument : Rat := ((1531959338835280927992203440051537640910681 : Rat) / 46205039170185988452510448291542025000000)
def q11EdgeS004G003082F03AtanArgument : Rat := ((410457161234387518903 : Rat) / 41744737470000000000)
theorem q11EdgeS004G003082F03U_exact : q11EdgeS004G003082X + frequencyEdge 3 = q11EdgeS004G003082F03U := by
  have hBridge1 : q11EdgeS004G003082X = N3.frac (479033973117136839209) (214953574453150205000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((479033973117136839209 : Int) * 2 + (7 : Int) * 214953574453150205000) * (214953574453150205000 : Int) = (1231371483703162556709 : Int) * 214953574453150205000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G003082X + frequencyEdge 3) = N3.frac (1231371483703162556709) (214953574453150205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G003082F03U = N3.frac (1231371483703162556709) (214953574453150205000) := rfl
  have hInt9 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1231371483703162556709 : Int) * 214953574453150205000 = (1231371483703162556709 : Int) * 214953574453150205000 := rfl
  have hBridge12 : (q11EdgeS004G003082X + frequencyEdge 3) = q11EdgeS004G003082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G003082F03LogArgument_exact : q11EdgeS004G003082F03U ^ 2 + q11EdgeS004G003082Y ^ 2 = q11EdgeS004G003082F03LogArgument := by
  have hBridge1 : q11EdgeS004G003082F03U = N3.frac (1231371483703162556709) (214953574453150205000) := rfl
  have hInt2 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1231371483703162556709 : Int) * (1231371483703162556709 : Int) * (46205039170185988452510448291542025000000 : Int) = (1516275730877327929984103440051537640910681 : Int) * 214953574453150205000 * 214953574453150205000 := rfl
  have hBridge6 : (q11EdgeS004G003082F03U * q11EdgeS004G003082F03U) = N3.frac (1516275730877327929984103440051537640910681) (46205039170185988452510448291542025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082F03U ^ 2) = (q11EdgeS004G003082F03U * q11EdgeS004G003082F03U) := pow_two q11EdgeS004G003082F03U
  have hBridge8 : (q11EdgeS004G003082F03U ^ 2) = N3.frac (1516275730877327929984103440051537640910681) (46205039170185988452510448291542025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082Y = N3.frac (25046842482000000) (42990714890630041) := rfl
  have hInt10 : (42990714890630041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (42990714890630041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1848201566807439538100417931661681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25046842482000000 : Int) * (25046842482000000 : Int) * (1848201566807439538100417931661681 : Int) = (627344318318119920324000000000000 : Int) * 42990714890630041 * 42990714890630041 := rfl
  have hBridge14 : (q11EdgeS004G003082Y * q11EdgeS004G003082Y) = N3.frac (627344318318119920324000000000000) (1848201566807439538100417931661681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G003082Y ^ 2) = (q11EdgeS004G003082Y * q11EdgeS004G003082Y) := pow_two q11EdgeS004G003082Y
  have hBridge16 : (q11EdgeS004G003082Y ^ 2) = N3.frac (627344318318119920324000000000000) (1848201566807439538100417931661681) := hBridge15.trans hBridge14
  have hInt17 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1848201566807439538100417931661681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1516275730877327929984103440051537640910681 : Int) * 1848201566807439538100417931661681 + (627344318318119920324000000000000 : Int) * 46205039170185988452510448291542025000000) * (46205039170185988452510448291542025000000 : Int) = (1531959338835280927992203440051537640910681 : Int) * 46205039170185988452510448291542025000000 * 1848201566807439538100417931661681 := rfl
  have hBridge21 : ((q11EdgeS004G003082F03U ^ 2) + (q11EdgeS004G003082Y ^ 2)) = N3.frac (1531959338835280927992203440051537640910681) (46205039170185988452510448291542025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G003082F03LogArgument = N3.frac (1531959338835280927992203440051537640910681) (46205039170185988452510448291542025000000) := rfl
  have hInt23 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1531959338835280927992203440051537640910681 : Int) * 46205039170185988452510448291542025000000 = (1531959338835280927992203440051537640910681 : Int) * 46205039170185988452510448291542025000000 := rfl
  have hBridge26 : ((q11EdgeS004G003082F03U ^ 2) + (q11EdgeS004G003082Y ^ 2)) = q11EdgeS004G003082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G003082F03AtanArgument_exact : q11EdgeS004G003082F03U / q11EdgeS004G003082Y = q11EdgeS004G003082F03AtanArgument := by
  have hBridge1 : q11EdgeS004G003082F03U = N3.frac (1231371483703162556709) (214953574453150205000) := rfl
  have hBridge2 : q11EdgeS004G003082Y = N3.frac (25046842482000000) (42990714890630041) := rfl
  have hInt3 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (42990714890630041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (41744737470000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (25046842482000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1231371483703162556709 : Int) * 42990714890630041 * (41744737470000000000 : Int) = (410457161234387518903 : Int) * 214953574453150205000 * (25046842482000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G003082F03U / q11EdgeS004G003082Y) = N3.frac (410457161234387518903) (41744737470000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G003082F03AtanArgument = N3.frac (410457161234387518903) (41744737470000000000) := rfl
  have hInt10 : (41744737470000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (41744737470000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (410457161234387518903 : Int) * 41744737470000000000 = (410457161234387518903 : Int) * 41744737470000000000 := rfl
  have hBridge13 : (q11EdgeS004G003082F03U / q11EdgeS004G003082Y) = q11EdgeS004G003082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G003082F03LogK : Int := 5
def q11EdgeS004G003082F03LogDown : Rat := ((1139220375485 : Rat) / 1099511627776)
def q11EdgeS004G003082F03LogUp : Rat := ((569610187743 : Rat) / 549755813888)
def q11EdgeS004G003082F03LogY : Rat := ((39708747709 : Rat) / 2238732003261)
theorem q11EdgeS004G003082F03LogK_exact : logRed q11EdgeS004G003082F03LogArgument = q11EdgeS004G003082F03LogK := by
  have hBridge1 : q11EdgeS004G003082F03LogArgument = N3.frac (1531959338835280927992203440051537640910681) (46205039170185988452510448291542025000000) := rfl
  have hInt2 : (46205039170185988452510448291542025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (22544583473886733429852348442484646679721 : Int) * 1531959338835280927992203440051537640910681 + (-747480920116992906291940102669375841484455 : Int) * 46205039170185988452510448291542025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G003082F03LogArgument.num = (1531959338835280927992203440051537640910681 : Int) ∧ q11EdgeS004G003082F03LogArgument.den = (46205039170185988452510448291542025000000 : Nat) := N3.canonical hInt2 (22544583473886733429852348442484646679721) (-747480920116992906291940102669375841484455) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1531959338835280927992203440051537640910681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1531959338835280927992203440051537640910681 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1531959338835280927992203440051537640910681 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 46205039170185988452510448291542025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (46205039170185988452510448291542025000000 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 46205039170185988452510448291542025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1478561253445951630480334345329344800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1531959338835280927992203440051537640910681 : Int) * 1 * (1478561253445951630480334345329344800000000 : Int) = (1531959338835280927992203440051537640910681 : Int) * 46205039170185988452510448291542025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS004G003082F03LogArgument / pow2z (5 : Int)) = N3.frac (1531959338835280927992203440051537640910681) (1478561253445951630480334345329344800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1478561253445951630480334345329344800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1478561253445951630480334345329344799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1531959338835280927992203440051537640910681 : Int) * 3 ≤ (4 : Int) * 1478561253445951630480334345329344800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1318366997277963737944727061162766277267957 rfl
  have hBridge42 : (q11EdgeS004G003082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1478561253445951630480334345329344800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1478561253445951630480334345329344799999999 rfl
  have hInt45 : (2 : Int) * 1478561253445951630480334345329344800000000 ≤ (1531959338835280927992203440051537640910681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1638755509613939523015941629495923322732043 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G003082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 135 = 5 := rfl
  have he : (Nat.log2 q11EdgeS004G003082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G003082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1531959338835280927992203440051537640910681 : Int) - (Nat.log2 46205039170185988452510448291542025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G003082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS004G003082F03LogDown_exact : rdn (q11EdgeS004G003082F03LogArgument / pow2z q11EdgeS004G003082F03LogK) = q11EdgeS004G003082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G003082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G003082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G003082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082F03LogArgument = N3.frac (1531959338835280927992203440051537640910681) (46205039170185988452510448291542025000000) := rfl
  have hInt10 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1478561253445951630480334345329344800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1531959338835280927992203440051537640910681 : Int) * 1 * (1478561253445951630480334345329344800000000 : Int) = (1531959338835280927992203440051537640910681 : Int) * 46205039170185988452510448291542025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082F03LogArgument / pow2z q11EdgeS004G003082F03LogK) = N3.frac (1531959338835280927992203440051537640910681) (1478561253445951630480334345329344800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1478561253445951630480334345329344800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1139220375485 : Int) * 1478561253445951630480334345329344800000000 ≤ (1531959338835280927992203440051537640910681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1155198446000984013575145844405609334675456 rfl
  have hInt18 : (1531959338835280927992203440051537640910681 : Int) * 1099511627776 < ((1139220375485 : Int)+1) * 1478561253445951630480334345329344800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 323362807444967616905188500923735465324543 rfl
  have hBridge19 : (rdn (q11EdgeS004G003082F03LogArgument / pow2z q11EdgeS004G003082F03LogK)) = N3.frac (1139220375485) 1099511627776 := root129_rdn_cert (1139220375485 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G003082F03LogDown = N3.frac (1139220375485) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1139220375485 : Int) * 1099511627776 = (1139220375485 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G003082F03LogArgument / pow2z q11EdgeS004G003082F03LogK)) = q11EdgeS004G003082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G003082F03LogUp_exact : rup (q11EdgeS004G003082F03LogArgument / pow2z q11EdgeS004G003082F03LogK) = q11EdgeS004G003082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G003082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G003082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G003082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082F03LogArgument = N3.frac (1531959338835280927992203440051537640910681) (46205039170185988452510448291542025000000) := rfl
  have hInt10 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1478561253445951630480334345329344800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1531959338835280927992203440051537640910681 : Int) * 1 * (1478561253445951630480334345329344800000000 : Int) = (1531959338835280927992203440051537640910681 : Int) * 46205039170185988452510448291542025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082F03LogArgument / pow2z q11EdgeS004G003082F03LogK) = N3.frac (1531959338835280927992203440051537640910681) (1478561253445951630480334345329344800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1478561253445951630480334345329344800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1139220375486 : Int)-1) * 1478561253445951630480334345329344800000000 < (1531959338835280927992203440051537640910681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1155198446000984013575145844405609334675455 rfl
  have hInt18 : (1531959338835280927992203440051537640910681 : Int) * 1099511627776 ≤ (1139220375486 : Int) * 1478561253445951630480334345329344800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 323362807444967616905188500923735465324544 rfl
  have hBridge19 : (rup (q11EdgeS004G003082F03LogArgument / pow2z q11EdgeS004G003082F03LogK)) = N3.frac (1139220375486) 1099511627776 := root129_rup_cert (1139220375486 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G003082F03LogUp = N3.frac (569610187743) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1139220375486 : Int) * 549755813888 = (569610187743 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G003082F03LogArgument / pow2z q11EdgeS004G003082F03LogK)) = q11EdgeS004G003082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G003082F03LogY_exact : logCoordinate q11EdgeS004G003082F03LogDown = q11EdgeS004G003082F03LogY := by
  have hBridge1 : q11EdgeS004G003082F03LogDown = N3.frac (1139220375485) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1139220375485 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (39708747709 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G003082F03LogDown - (1 : Rat)) = N3.frac (39708747709) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1139220375485 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2238732003261 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G003082F03LogDown + (1 : Rat)) = N3.frac (2238732003261) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2238732003261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2238732003261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39708747709 : Int) * 1099511627776 * (2238732003261 : Int) = (39708747709 : Int) * 1099511627776 * (2238732003261 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G003082F03LogDown - (1 : Rat)) / (q11EdgeS004G003082F03LogDown + (1 : Rat))) = N3.frac (39708747709) (2238732003261) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G003082F03LogDown = ((q11EdgeS004G003082F03LogDown - (1 : Rat)) / (q11EdgeS004G003082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G003082F03LogDown = N3.frac (39708747709) (2238732003261) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G003082F03LogY = N3.frac (39708747709) (2238732003261) := rfl
  have hInt23 : (2238732003261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2238732003261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39708747709 : Int) * 2238732003261 = (39708747709 : Int) * 2238732003261 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G003082F03LogDown = q11EdgeS004G003082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G003082F03LogH0 : Rat := ((405887897135895516234013858547816957833470652173942956353787858705895820427554168772309208267102094112810810296599432923646884 : Rat) / 405845328527474950980534938339391878875577486110490455288172968466944250278864071048880932477401596570010021634938611424973795)
def q11EdgeS004G003082F03LogH1 : Rat := ((26997097267461529316818648569921524081407158895801182661873405692348357511659805021687476490595266169 : Rat) / 80976003003763903048161088401424884483328604212937326979334004396418514545687519937090324333915376395)
def q11EdgeS004G003082F03LogH2 : Rat := ((3232062301147539452622815802684356015630959120352878454361045546638211831584 : Rat) / 16156679901322744092535078632282603763947524683784706053863856432404365706995)
def q11EdgeS004G003082F03LogH3 : Rat := ((92126833612975870866735724840962015898916792201677 : Rat) / 644730032974516682690281045378937118617310234361119)
def q11EdgeS004G003082F03LogH4 : Rat := ((2042419328462098680581980 : Rat) / 18377043602225037086991777)
def q11EdgeS004G003082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G003082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G003082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G003082F03LogP1 : Rat := ((1576784644617012748681 : Rat) / 5011920982425010114634121)
def q11EdgeS004G003082F03LogP2 : Rat := ((2486249815499999190925568841162882867239761 : Rat) / 25119351934072078546374586183594952673401697442641)
def q11EdgeS004G003082F03LogP3 : Rat := ((3920280531762279738833144714856770151003744065379731342063505241 : Rat) / 125896207023294109811961651680124185173617075458062644575562517655098953561)
def q11EdgeS004G003082F03LogP4 : Rat := ((6181438145073780017127689611148187269681088556889547965913435744214247607207059337121 : Rat) / 630981841587770673102553935595518580389573539321589560877927306985079334122240415094210319485054881)
def q11EdgeS004G003082F03LogP5 : Rat := ((9746796748802206718734553013967479920798978301384020701524336544925578956503942649854366877028094027087401 : Rat) / 3162431131382921695952220298748508147082421969692133417829919234807357794380758995186085188135596856389688480272248920194601)
def q11EdgeS004G003082F03LogP6 : Rat := ((15368599447714342800227754166552612267652152967590381572535112295905605799624390810284823924640364669645640154781959759634468081 : Rat) / 15849854942852129142077525903897352500043468146261903220636155790954630199282161824382208820737300137442337455698133379045845188425185030717234580721)
theorem q11EdgeS004G003082F03LogH6_exact : hsum (q11EdgeS004G003082F03LogY ^ 2) 6 0 = q11EdgeS004G003082F03LogH6 := by
  have hBridge1 : q11EdgeS004G003082F03LogY = N3.frac (39708747709) (2238732003261) := rfl
  have hInt2 : (2238732003261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2238732003261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5011920982425010114634121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39708747709 : Int) * (39708747709 : Int) * (5011920982425010114634121 : Int) = (1576784644617012748681 : Int) * 2238732003261 * 2238732003261 := rfl
  have hBridge6 : (q11EdgeS004G003082F03LogY * q11EdgeS004G003082F03LogY) = N3.frac (1576784644617012748681) (5011920982425010114634121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082F03LogY ^ 2) = (q11EdgeS004G003082F03LogY * q11EdgeS004G003082F03LogY) := pow_two q11EdgeS004G003082F03LogY
  have hBridge8 : (q11EdgeS004G003082F03LogY ^ 2) = N3.frac (1576784644617012748681) (5011920982425010114634121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G003082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G003082F03LogH5_exact : hsum (q11EdgeS004G003082F03LogY ^ 2) 5 1 = q11EdgeS004G003082F03LogH5 := by
  have hBridge1 : q11EdgeS004G003082F03LogY = N3.frac (39708747709) (2238732003261) := rfl
  have hInt2 : (2238732003261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2238732003261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5011920982425010114634121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39708747709 : Int) * (39708747709 : Int) * (5011920982425010114634121 : Int) = (1576784644617012748681 : Int) * 2238732003261 * 2238732003261 := rfl
  have hBridge6 : (q11EdgeS004G003082F03LogY * q11EdgeS004G003082F03LogY) = N3.frac (1576784644617012748681) (5011920982425010114634121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082F03LogY ^ 2) = (q11EdgeS004G003082F03LogY * q11EdgeS004G003082F03LogY) := pow_two q11EdgeS004G003082F03LogY
  have hBridge8 : (q11EdgeS004G003082F03LogY ^ 2) = N3.frac (1576784644617012748681) (5011920982425010114634121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5011920982425010114634121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1576784644617012748681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5011920982425010114634121 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G003082F03LogY ^ 2) * q11EdgeS004G003082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G003082F03LogY ^ 2) * q11EdgeS004G003082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G003082F03LogY ^ 2) * q11EdgeS004G003082F03LogH6)) = q11EdgeS004G003082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082F03LogY ^ 2) 5 0 q11EdgeS004G003082F03LogH6 q11EdgeS004G003082F03LogH5 q11EdgeS004G003082F03LogH6_exact hBridge32
theorem q11EdgeS004G003082F03LogH4_exact : hsum (q11EdgeS004G003082F03LogY ^ 2) 4 2 = q11EdgeS004G003082F03LogH4 := by
  have hBridge1 : q11EdgeS004G003082F03LogY = N3.frac (39708747709) (2238732003261) := rfl
  have hInt2 : (2238732003261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2238732003261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5011920982425010114634121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39708747709 : Int) * (39708747709 : Int) * (5011920982425010114634121 : Int) = (1576784644617012748681 : Int) * 2238732003261 * 2238732003261 := rfl
  have hBridge6 : (q11EdgeS004G003082F03LogY * q11EdgeS004G003082F03LogY) = N3.frac (1576784644617012748681) (5011920982425010114634121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082F03LogY ^ 2) = (q11EdgeS004G003082F03LogY * q11EdgeS004G003082F03LogY) := pow_two q11EdgeS004G003082F03LogY
  have hBridge8 : (q11EdgeS004G003082F03LogY ^ 2) = N3.frac (1576784644617012748681) (5011920982425010114634121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082F03LogH4 = N3.frac (2042419328462098680581980) (18377043602225037086991777) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5011920982425010114634121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55131130806675111260975331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1576784644617012748681 : Int) * (1 : Int) * (55131130806675111260975331 : Int) = (1576784644617012748681 : Int) * 5011920982425010114634121 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G003082F03LogY ^ 2) * q11EdgeS004G003082F03LogH5) = N3.frac (1576784644617012748681) (55131130806675111260975331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55131130806675111260975331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18377043602225037086991777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55131130806675111260975331 + (1576784644617012748681 : Int) * 9) * (18377043602225037086991777 : Int) = (2042419328462098680581980 : Int) * 9 * 55131130806675111260975331 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G003082F03LogY ^ 2) * q11EdgeS004G003082F03LogH5)) = N3.frac (2042419328462098680581980) (18377043602225037086991777) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18377043602225037086991777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18377043602225037086991777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2042419328462098680581980 : Int) * 18377043602225037086991777 = (2042419328462098680581980 : Int) * 18377043602225037086991777 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G003082F03LogY ^ 2) * q11EdgeS004G003082F03LogH5)) = q11EdgeS004G003082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082F03LogY ^ 2) 4 1 q11EdgeS004G003082F03LogH5 q11EdgeS004G003082F03LogH4 q11EdgeS004G003082F03LogH5_exact hBridge32
theorem q11EdgeS004G003082F03LogH3_exact : hsum (q11EdgeS004G003082F03LogY ^ 2) 3 3 = q11EdgeS004G003082F03LogH3 := by
  have hBridge1 : q11EdgeS004G003082F03LogY = N3.frac (39708747709) (2238732003261) := rfl
  have hInt2 : (2238732003261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2238732003261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5011920982425010114634121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39708747709 : Int) * (39708747709 : Int) * (5011920982425010114634121 : Int) = (1576784644617012748681 : Int) * 2238732003261 * 2238732003261 := rfl
  have hBridge6 : (q11EdgeS004G003082F03LogY * q11EdgeS004G003082F03LogY) = N3.frac (1576784644617012748681) (5011920982425010114634121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082F03LogY ^ 2) = (q11EdgeS004G003082F03LogY * q11EdgeS004G003082F03LogY) := pow_two q11EdgeS004G003082F03LogY
  have hBridge8 : (q11EdgeS004G003082F03LogY ^ 2) = N3.frac (1576784644617012748681) (5011920982425010114634121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082F03LogH3 = N3.frac (92126833612975870866735724840962015898916792201677) (644730032974516682690281045378937118617310234361119) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082F03LogH4 = N3.frac (2042419328462098680581980) (18377043602225037086991777) := rfl
  have hInt19 : (5011920982425010114634121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18377043602225037086991777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (92104290424930954670040149339848159802472890623017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1576784644617012748681 : Int) * (2042419328462098680581980 : Int) * (92104290424930954670040149339848159802472890623017 : Int) = (3220455434988028099367928730550870920557368380 : Int) * 5011920982425010114634121 * 18377043602225037086991777 := rfl
  have hBridge23 : ((q11EdgeS004G003082F03LogY ^ 2) * q11EdgeS004G003082F03LogH4) = N3.frac (3220455434988028099367928730550870920557368380) (92104290424930954670040149339848159802472890623017) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (92104290424930954670040149339848159802472890623017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (644730032974516682690281045378937118617310234361119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 92104290424930954670040149339848159802472890623017 + (3220455434988028099367928730550870920557368380 : Int) * 7) * (644730032974516682690281045378937118617310234361119 : Int) = (92126833612975870866735724840962015898916792201677 : Int) * 7 * 92104290424930954670040149339848159802472890623017 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G003082F03LogY ^ 2) * q11EdgeS004G003082F03LogH4)) = N3.frac (92126833612975870866735724840962015898916792201677) (644730032974516682690281045378937118617310234361119) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (644730032974516682690281045378937118617310234361119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (644730032974516682690281045378937118617310234361119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (92126833612975870866735724840962015898916792201677 : Int) * 644730032974516682690281045378937118617310234361119 = (92126833612975870866735724840962015898916792201677 : Int) * 644730032974516682690281045378937118617310234361119 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G003082F03LogY ^ 2) * q11EdgeS004G003082F03LogH4)) = q11EdgeS004G003082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082F03LogY ^ 2) 3 2 q11EdgeS004G003082F03LogH4 q11EdgeS004G003082F03LogH3 q11EdgeS004G003082F03LogH4_exact hBridge32
theorem q11EdgeS004G003082F03LogH2_exact : hsum (q11EdgeS004G003082F03LogY ^ 2) 2 4 = q11EdgeS004G003082F03LogH2 := by
  have hBridge1 : q11EdgeS004G003082F03LogY = N3.frac (39708747709) (2238732003261) := rfl
  have hInt2 : (2238732003261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2238732003261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5011920982425010114634121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39708747709 : Int) * (39708747709 : Int) * (5011920982425010114634121 : Int) = (1576784644617012748681 : Int) * 2238732003261 * 2238732003261 := rfl
  have hBridge6 : (q11EdgeS004G003082F03LogY * q11EdgeS004G003082F03LogY) = N3.frac (1576784644617012748681) (5011920982425010114634121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082F03LogY ^ 2) = (q11EdgeS004G003082F03LogY * q11EdgeS004G003082F03LogY) := pow_two q11EdgeS004G003082F03LogY
  have hBridge8 : (q11EdgeS004G003082F03LogY ^ 2) = N3.frac (1576784644617012748681) (5011920982425010114634121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082F03LogH2 = N3.frac (3232062301147539452622815802684356015630959120352878454361045546638211831584) (16156679901322744092535078632282603763947524683784706053863856432404365706995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082F03LogH3 = N3.frac (92126833612975870866735724840962015898916792201677) (644730032974516682690281045378937118617310234361119) := rfl
  have hInt19 : (5011920982425010114634121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (644730032974516682690281045378937118617310234361119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3231335980264548818507015726456520752789504936756941210772771286480873141399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1576784644617012748681 : Int) * (92126833612975870866735724840962015898916792201677 : Int) * (3231335980264548818507015726456520752789504936756941210772771286480873141399 : Int) = (145264176598126823160015245567052568290836719187448717654852031467738037 : Int) * 5011920982425010114634121 * 644730032974516682690281045378937118617310234361119 := rfl
  have hBridge23 : ((q11EdgeS004G003082F03LogY ^ 2) * q11EdgeS004G003082F03LogH3) = N3.frac (145264176598126823160015245567052568290836719187448717654852031467738037) (3231335980264548818507015726456520752789504936756941210772771286480873141399) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3231335980264548818507015726456520752789504936756941210772771286480873141399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16156679901322744092535078632282603763947524683784706053863856432404365706995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3231335980264548818507015726456520752789504936756941210772771286480873141399 + (145264176598126823160015245567052568290836719187448717654852031467738037 : Int) * 5) * (16156679901322744092535078632282603763947524683784706053863856432404365706995 : Int) = (3232062301147539452622815802684356015630959120352878454361045546638211831584 : Int) * 5 * 3231335980264548818507015726456520752789504936756941210772771286480873141399 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G003082F03LogY ^ 2) * q11EdgeS004G003082F03LogH3)) = N3.frac (3232062301147539452622815802684356015630959120352878454361045546638211831584) (16156679901322744092535078632282603763947524683784706053863856432404365706995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16156679901322744092535078632282603763947524683784706053863856432404365706995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16156679901322744092535078632282603763947524683784706053863856432404365706995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3232062301147539452622815802684356015630959120352878454361045546638211831584 : Int) * 16156679901322744092535078632282603763947524683784706053863856432404365706995 = (3232062301147539452622815802684356015630959120352878454361045546638211831584 : Int) * 16156679901322744092535078632282603763947524683784706053863856432404365706995 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G003082F03LogY ^ 2) * q11EdgeS004G003082F03LogH3)) = q11EdgeS004G003082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082F03LogY ^ 2) 2 3 q11EdgeS004G003082F03LogH3 q11EdgeS004G003082F03LogH2 q11EdgeS004G003082F03LogH3_exact hBridge32
theorem q11EdgeS004G003082F03LogH1_exact : hsum (q11EdgeS004G003082F03LogY ^ 2) 1 5 = q11EdgeS004G003082F03LogH1 := by
  have hBridge1 : q11EdgeS004G003082F03LogY = N3.frac (39708747709) (2238732003261) := rfl
  have hInt2 : (2238732003261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2238732003261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5011920982425010114634121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39708747709 : Int) * (39708747709 : Int) * (5011920982425010114634121 : Int) = (1576784644617012748681 : Int) * 2238732003261 * 2238732003261 := rfl
  have hBridge6 : (q11EdgeS004G003082F03LogY * q11EdgeS004G003082F03LogY) = N3.frac (1576784644617012748681) (5011920982425010114634121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082F03LogY ^ 2) = (q11EdgeS004G003082F03LogY * q11EdgeS004G003082F03LogY) := pow_two q11EdgeS004G003082F03LogY
  have hBridge8 : (q11EdgeS004G003082F03LogY ^ 2) = N3.frac (1576784644617012748681) (5011920982425010114634121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082F03LogH1 = N3.frac (26997097267461529316818648569921524081407158895801182661873405692348357511659805021687476490595266169) (80976003003763903048161088401424884483328604212937326979334004396418514545687519937090324333915376395) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082F03LogH2 = N3.frac (3232062301147539452622815802684356015630959120352878454361045546638211831584) (16156679901322744092535078632282603763947524683784706053863856432404365706995) := rfl
  have hInt19 : (5011920982425010114634121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16156679901322744092535078632282603763947524683784706053863856432404365706995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (80976003003763903048161088401424884483328604212937326979334004396418514545687519937090324333915376395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1576784644617012748681 : Int) * (3232062301147539452622815802684356015630959120352878454361045546638211831584 : Int) * (80976003003763903048161088401424884483328604212937326979334004396418514545687519937090324333915376395 : Int) = (5096266206894967431619102779895920297624158155407002095404226875519329763965042657368379290140704 : Int) * 5011920982425010114634121 * 16156679901322744092535078632282603763947524683784706053863856432404365706995 := rfl
  have hBridge23 : ((q11EdgeS004G003082F03LogY ^ 2) * q11EdgeS004G003082F03LogH2) = N3.frac (5096266206894967431619102779895920297624158155407002095404226875519329763965042657368379290140704) (80976003003763903048161088401424884483328604212937326979334004396418514545687519937090324333915376395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (80976003003763903048161088401424884483328604212937326979334004396418514545687519937090324333915376395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (80976003003763903048161088401424884483328604212937326979334004396418514545687519937090324333915376395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 80976003003763903048161088401424884483328604212937326979334004396418514545687519937090324333915376395 + (5096266206894967431619102779895920297624158155407002095404226875519329763965042657368379290140704 : Int) * 3) * (80976003003763903048161088401424884483328604212937326979334004396418514545687519937090324333915376395 : Int) = (26997097267461529316818648569921524081407158895801182661873405692348357511659805021687476490595266169 : Int) * 3 * 80976003003763903048161088401424884483328604212937326979334004396418514545687519937090324333915376395 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G003082F03LogY ^ 2) * q11EdgeS004G003082F03LogH2)) = N3.frac (26997097267461529316818648569921524081407158895801182661873405692348357511659805021687476490595266169) (80976003003763903048161088401424884483328604212937326979334004396418514545687519937090324333915376395) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (80976003003763903048161088401424884483328604212937326979334004396418514545687519937090324333915376395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (80976003003763903048161088401424884483328604212937326979334004396418514545687519937090324333915376395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (26997097267461529316818648569921524081407158895801182661873405692348357511659805021687476490595266169 : Int) * 80976003003763903048161088401424884483328604212937326979334004396418514545687519937090324333915376395 = (26997097267461529316818648569921524081407158895801182661873405692348357511659805021687476490595266169 : Int) * 80976003003763903048161088401424884483328604212937326979334004396418514545687519937090324333915376395 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G003082F03LogY ^ 2) * q11EdgeS004G003082F03LogH2)) = q11EdgeS004G003082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082F03LogY ^ 2) 1 4 q11EdgeS004G003082F03LogH2 q11EdgeS004G003082F03LogH1 q11EdgeS004G003082F03LogH2_exact hBridge32
theorem q11EdgeS004G003082F03LogH0_exact : hsum (q11EdgeS004G003082F03LogY ^ 2) 0 6 = q11EdgeS004G003082F03LogH0 := by
  have hBridge1 : q11EdgeS004G003082F03LogY = N3.frac (39708747709) (2238732003261) := rfl
  have hInt2 : (2238732003261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2238732003261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5011920982425010114634121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39708747709 : Int) * (39708747709 : Int) * (5011920982425010114634121 : Int) = (1576784644617012748681 : Int) * 2238732003261 * 2238732003261 := rfl
  have hBridge6 : (q11EdgeS004G003082F03LogY * q11EdgeS004G003082F03LogY) = N3.frac (1576784644617012748681) (5011920982425010114634121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082F03LogY ^ 2) = (q11EdgeS004G003082F03LogY * q11EdgeS004G003082F03LogY) := pow_two q11EdgeS004G003082F03LogY
  have hBridge8 : (q11EdgeS004G003082F03LogY ^ 2) = N3.frac (1576784644617012748681) (5011920982425010114634121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082F03LogH0 = N3.frac (405887897135895516234013858547816957833470652173942956353787858705895820427554168772309208267102094112810810296599432923646884) (405845328527474950980534938339391878875577486110490455288172968466944250278864071048880932477401596570010021634938611424973795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082F03LogH1 = N3.frac (26997097267461529316818648569921524081407158895801182661873405692348357511659805021687476490595266169) (80976003003763903048161088401424884483328604212937326979334004396418514545687519937090324333915376395) := rfl
  have hInt19 : (5011920982425010114634121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (80976003003763903048161088401424884483328604212937326979334004396418514545687519937090324333915376395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (405845328527474950980534938339391878875577486110490455288172968466944250278864071048880932477401596570010021634938611424973795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1576784644617012748681 : Int) * (26997097267461529316818648569921524081407158895801182661873405692348357511659805021687476490595266169 : Int) * (405845328527474950980534938339391878875577486110490455288172968466944250278864071048880932477401596570010021634938611424973795 : Int) = (42568608420565253478920208425078957893166063452501065614890238951570148690097723428275789700497542800788661660821498673089 : Int) * 5011920982425010114634121 * 80976003003763903048161088401424884483328604212937326979334004396418514545687519937090324333915376395 := rfl
  have hBridge23 : ((q11EdgeS004G003082F03LogY ^ 2) * q11EdgeS004G003082F03LogH1) = N3.frac (42568608420565253478920208425078957893166063452501065614890238951570148690097723428275789700497542800788661660821498673089) (405845328527474950980534938339391878875577486110490455288172968466944250278864071048880932477401596570010021634938611424973795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (405845328527474950980534938339391878875577486110490455288172968466944250278864071048880932477401596570010021634938611424973795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (405845328527474950980534938339391878875577486110490455288172968466944250278864071048880932477401596570010021634938611424973795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 405845328527474950980534938339391878875577486110490455288172968466944250278864071048880932477401596570010021634938611424973795 + (42568608420565253478920208425078957893166063452501065614890238951570148690097723428275789700497542800788661660821498673089 : Int) * 1) * (405845328527474950980534938339391878875577486110490455288172968466944250278864071048880932477401596570010021634938611424973795 : Int) = (405887897135895516234013858547816957833470652173942956353787858705895820427554168772309208267102094112810810296599432923646884 : Int) * 1 * 405845328527474950980534938339391878875577486110490455288172968466944250278864071048880932477401596570010021634938611424973795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G003082F03LogY ^ 2) * q11EdgeS004G003082F03LogH1)) = N3.frac (405887897135895516234013858547816957833470652173942956353787858705895820427554168772309208267102094112810810296599432923646884) (405845328527474950980534938339391878875577486110490455288172968466944250278864071048880932477401596570010021634938611424973795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (405845328527474950980534938339391878875577486110490455288172968466944250278864071048880932477401596570010021634938611424973795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (405845328527474950980534938339391878875577486110490455288172968466944250278864071048880932477401596570010021634938611424973795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (405887897135895516234013858547816957833470652173942956353787858705895820427554168772309208267102094112810810296599432923646884 : Int) * 405845328527474950980534938339391878875577486110490455288172968466944250278864071048880932477401596570010021634938611424973795 = (405887897135895516234013858547816957833470652173942956353787858705895820427554168772309208267102094112810810296599432923646884 : Int) * 405845328527474950980534938339391878875577486110490455288172968466944250278864071048880932477401596570010021634938611424973795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G003082F03LogY ^ 2) * q11EdgeS004G003082F03LogH1)) = q11EdgeS004G003082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082F03LogY ^ 2) 0 5 q11EdgeS004G003082F03LogH1 q11EdgeS004G003082F03LogH0 q11EdgeS004G003082F03LogH1_exact hBridge32
theorem q11EdgeS004G003082F03LogP0_exact : (q11EdgeS004G003082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G003082F03LogP0 := by
  have hBridge1 : q11EdgeS004G003082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G003082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G003082F03LogP1_exact : (q11EdgeS004G003082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G003082F03LogP1 := by
  have hBridge1 : q11EdgeS004G003082F03LogP1 = N3.frac (1576784644617012748681) (5011920982425010114634121) := rfl
  have hBridge2 : q11EdgeS004G003082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G003082F03LogY = N3.frac (39708747709) (2238732003261) := rfl
  have hInt4 : (2238732003261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2238732003261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5011920982425010114634121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (39708747709 : Int) * (39708747709 : Int) * (5011920982425010114634121 : Int) = (1576784644617012748681 : Int) * 2238732003261 * 2238732003261 := rfl
  have hBridge8 : (q11EdgeS004G003082F03LogY * q11EdgeS004G003082F03LogY) = N3.frac (1576784644617012748681) (5011920982425010114634121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082F03LogY ^ 2) = (q11EdgeS004G003082F03LogY * q11EdgeS004G003082F03LogY) := pow_two q11EdgeS004G003082F03LogY
  have hBridge10 : (q11EdgeS004G003082F03LogY ^ 2) = N3.frac (1576784644617012748681) (5011920982425010114634121) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5011920982425010114634121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5011920982425010114634121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1576784644617012748681 : Int) * (5011920982425010114634121 : Int) = (1576784644617012748681 : Int) * 1 * 5011920982425010114634121 := rfl
  have hBridge15 : (q11EdgeS004G003082F03LogP0 * (q11EdgeS004G003082F03LogY ^ 2)) = N3.frac (1576784644617012748681) (5011920982425010114634121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5011920982425010114634121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5011920982425010114634121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1576784644617012748681 : Int) * 5011920982425010114634121 = (1576784644617012748681 : Int) * 5011920982425010114634121 := rfl
  have hBridge19 : (q11EdgeS004G003082F03LogP0 * (q11EdgeS004G003082F03LogY ^ 2)) = q11EdgeS004G003082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082F03LogY ^ 2) 0 q11EdgeS004G003082F03LogP0 q11EdgeS004G003082F03LogP1 q11EdgeS004G003082F03LogP0_exact hBridge19
theorem q11EdgeS004G003082F03LogP2_exact : (q11EdgeS004G003082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G003082F03LogP2 := by
  have hBridge1 : q11EdgeS004G003082F03LogP2 = N3.frac (2486249815499999190925568841162882867239761) (25119351934072078546374586183594952673401697442641) := rfl
  have hBridge2 : q11EdgeS004G003082F03LogP1 = N3.frac (1576784644617012748681) (5011920982425010114634121) := rfl
  have hBridge3 : q11EdgeS004G003082F03LogY = N3.frac (39708747709) (2238732003261) := rfl
  have hInt4 : (2238732003261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2238732003261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5011920982425010114634121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (39708747709 : Int) * (39708747709 : Int) * (5011920982425010114634121 : Int) = (1576784644617012748681 : Int) * 2238732003261 * 2238732003261 := rfl
  have hBridge8 : (q11EdgeS004G003082F03LogY * q11EdgeS004G003082F03LogY) = N3.frac (1576784644617012748681) (5011920982425010114634121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082F03LogY ^ 2) = (q11EdgeS004G003082F03LogY * q11EdgeS004G003082F03LogY) := pow_two q11EdgeS004G003082F03LogY
  have hBridge10 : (q11EdgeS004G003082F03LogY ^ 2) = N3.frac (1576784644617012748681) (5011920982425010114634121) := hBridge9.trans hBridge8
  have hInt11 : (5011920982425010114634121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5011920982425010114634121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25119351934072078546374586183594952673401697442641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1576784644617012748681 : Int) * (1576784644617012748681 : Int) * (25119351934072078546374586183594952673401697442641 : Int) = (2486249815499999190925568841162882867239761 : Int) * 5011920982425010114634121 * 5011920982425010114634121 := rfl
  have hBridge15 : (q11EdgeS004G003082F03LogP1 * (q11EdgeS004G003082F03LogY ^ 2)) = N3.frac (2486249815499999190925568841162882867239761) (25119351934072078546374586183594952673401697442641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25119351934072078546374586183594952673401697442641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (25119351934072078546374586183594952673401697442641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2486249815499999190925568841162882867239761 : Int) * 25119351934072078546374586183594952673401697442641 = (2486249815499999190925568841162882867239761 : Int) * 25119351934072078546374586183594952673401697442641 := rfl
  have hBridge19 : (q11EdgeS004G003082F03LogP1 * (q11EdgeS004G003082F03LogY ^ 2)) = q11EdgeS004G003082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082F03LogY ^ 2) 1 q11EdgeS004G003082F03LogP1 q11EdgeS004G003082F03LogP2 q11EdgeS004G003082F03LogP1_exact hBridge19
theorem q11EdgeS004G003082F03LogP3_exact : (q11EdgeS004G003082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G003082F03LogP3 := by
  have hBridge1 : q11EdgeS004G003082F03LogP3 = N3.frac (3920280531762279738833144714856770151003744065379731342063505241) (125896207023294109811961651680124185173617075458062644575562517655098953561) := rfl
  have hBridge2 : q11EdgeS004G003082F03LogP2 = N3.frac (2486249815499999190925568841162882867239761) (25119351934072078546374586183594952673401697442641) := rfl
  have hBridge3 : q11EdgeS004G003082F03LogY = N3.frac (39708747709) (2238732003261) := rfl
  have hInt4 : (2238732003261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2238732003261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5011920982425010114634121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (39708747709 : Int) * (39708747709 : Int) * (5011920982425010114634121 : Int) = (1576784644617012748681 : Int) * 2238732003261 * 2238732003261 := rfl
  have hBridge8 : (q11EdgeS004G003082F03LogY * q11EdgeS004G003082F03LogY) = N3.frac (1576784644617012748681) (5011920982425010114634121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082F03LogY ^ 2) = (q11EdgeS004G003082F03LogY * q11EdgeS004G003082F03LogY) := pow_two q11EdgeS004G003082F03LogY
  have hBridge10 : (q11EdgeS004G003082F03LogY ^ 2) = N3.frac (1576784644617012748681) (5011920982425010114634121) := hBridge9.trans hBridge8
  have hInt11 : (25119351934072078546374586183594952673401697442641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5011920982425010114634121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (125896207023294109811961651680124185173617075458062644575562517655098953561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2486249815499999190925568841162882867239761 : Int) * (1576784644617012748681 : Int) * (125896207023294109811961651680124185173617075458062644575562517655098953561 : Int) = (3920280531762279738833144714856770151003744065379731342063505241 : Int) * 25119351934072078546374586183594952673401697442641 * 5011920982425010114634121 := rfl
  have hBridge15 : (q11EdgeS004G003082F03LogP2 * (q11EdgeS004G003082F03LogY ^ 2)) = N3.frac (3920280531762279738833144714856770151003744065379731342063505241) (125896207023294109811961651680124185173617075458062644575562517655098953561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (125896207023294109811961651680124185173617075458062644575562517655098953561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (125896207023294109811961651680124185173617075458062644575562517655098953561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3920280531762279738833144714856770151003744065379731342063505241 : Int) * 125896207023294109811961651680124185173617075458062644575562517655098953561 = (3920280531762279738833144714856770151003744065379731342063505241 : Int) * 125896207023294109811961651680124185173617075458062644575562517655098953561 := rfl
  have hBridge19 : (q11EdgeS004G003082F03LogP2 * (q11EdgeS004G003082F03LogY ^ 2)) = q11EdgeS004G003082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082F03LogY ^ 2) 2 q11EdgeS004G003082F03LogP2 q11EdgeS004G003082F03LogP3 q11EdgeS004G003082F03LogP2_exact hBridge19
theorem q11EdgeS004G003082F03LogP4_exact : (q11EdgeS004G003082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G003082F03LogP4 := by
  have hBridge1 : q11EdgeS004G003082F03LogP4 = N3.frac (6181438145073780017127689611148187269681088556889547965913435744214247607207059337121) (630981841587770673102553935595518580389573539321589560877927306985079334122240415094210319485054881) := rfl
  have hBridge2 : q11EdgeS004G003082F03LogP3 = N3.frac (3920280531762279738833144714856770151003744065379731342063505241) (125896207023294109811961651680124185173617075458062644575562517655098953561) := rfl
  have hBridge3 : q11EdgeS004G003082F03LogY = N3.frac (39708747709) (2238732003261) := rfl
  have hInt4 : (2238732003261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2238732003261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5011920982425010114634121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (39708747709 : Int) * (39708747709 : Int) * (5011920982425010114634121 : Int) = (1576784644617012748681 : Int) * 2238732003261 * 2238732003261 := rfl
  have hBridge8 : (q11EdgeS004G003082F03LogY * q11EdgeS004G003082F03LogY) = N3.frac (1576784644617012748681) (5011920982425010114634121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082F03LogY ^ 2) = (q11EdgeS004G003082F03LogY * q11EdgeS004G003082F03LogY) := pow_two q11EdgeS004G003082F03LogY
  have hBridge10 : (q11EdgeS004G003082F03LogY ^ 2) = N3.frac (1576784644617012748681) (5011920982425010114634121) := hBridge9.trans hBridge8
  have hInt11 : (125896207023294109811961651680124185173617075458062644575562517655098953561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5011920982425010114634121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (630981841587770673102553935595518580389573539321589560877927306985079334122240415094210319485054881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3920280531762279738833144714856770151003744065379731342063505241 : Int) * (1576784644617012748681 : Int) * (630981841587770673102553935595518580389573539321589560877927306985079334122240415094210319485054881 : Int) = (6181438145073780017127689611148187269681088556889547965913435744214247607207059337121 : Int) * 125896207023294109811961651680124185173617075458062644575562517655098953561 * 5011920982425010114634121 := rfl
  have hBridge15 : (q11EdgeS004G003082F03LogP3 * (q11EdgeS004G003082F03LogY ^ 2)) = N3.frac (6181438145073780017127689611148187269681088556889547965913435744214247607207059337121) (630981841587770673102553935595518580389573539321589560877927306985079334122240415094210319485054881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (630981841587770673102553935595518580389573539321589560877927306985079334122240415094210319485054881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (630981841587770673102553935595518580389573539321589560877927306985079334122240415094210319485054881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6181438145073780017127689611148187269681088556889547965913435744214247607207059337121 : Int) * 630981841587770673102553935595518580389573539321589560877927306985079334122240415094210319485054881 = (6181438145073780017127689611148187269681088556889547965913435744214247607207059337121 : Int) * 630981841587770673102553935595518580389573539321589560877927306985079334122240415094210319485054881 := rfl
  have hBridge19 : (q11EdgeS004G003082F03LogP3 * (q11EdgeS004G003082F03LogY ^ 2)) = q11EdgeS004G003082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082F03LogY ^ 2) 3 q11EdgeS004G003082F03LogP3 q11EdgeS004G003082F03LogP4 q11EdgeS004G003082F03LogP3_exact hBridge19
theorem q11EdgeS004G003082F03LogP5_exact : (q11EdgeS004G003082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G003082F03LogP5 := by
  have hBridge1 : q11EdgeS004G003082F03LogP5 = N3.frac (9746796748802206718734553013967479920798978301384020701524336544925578956503942649854366877028094027087401) (3162431131382921695952220298748508147082421969692133417829919234807357794380758995186085188135596856389688480272248920194601) := rfl
  have hBridge2 : q11EdgeS004G003082F03LogP4 = N3.frac (6181438145073780017127689611148187269681088556889547965913435744214247607207059337121) (630981841587770673102553935595518580389573539321589560877927306985079334122240415094210319485054881) := rfl
  have hBridge3 : q11EdgeS004G003082F03LogY = N3.frac (39708747709) (2238732003261) := rfl
  have hInt4 : (2238732003261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2238732003261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5011920982425010114634121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (39708747709 : Int) * (39708747709 : Int) * (5011920982425010114634121 : Int) = (1576784644617012748681 : Int) * 2238732003261 * 2238732003261 := rfl
  have hBridge8 : (q11EdgeS004G003082F03LogY * q11EdgeS004G003082F03LogY) = N3.frac (1576784644617012748681) (5011920982425010114634121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082F03LogY ^ 2) = (q11EdgeS004G003082F03LogY * q11EdgeS004G003082F03LogY) := pow_two q11EdgeS004G003082F03LogY
  have hBridge10 : (q11EdgeS004G003082F03LogY ^ 2) = N3.frac (1576784644617012748681) (5011920982425010114634121) := hBridge9.trans hBridge8
  have hInt11 : (630981841587770673102553935595518580389573539321589560877927306985079334122240415094210319485054881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5011920982425010114634121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3162431131382921695952220298748508147082421969692133417829919234807357794380758995186085188135596856389688480272248920194601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6181438145073780017127689611148187269681088556889547965913435744214247607207059337121 : Int) * (1576784644617012748681 : Int) * (3162431131382921695952220298748508147082421969692133417829919234807357794380758995186085188135596856389688480272248920194601 : Int) = (9746796748802206718734553013967479920798978301384020701524336544925578956503942649854366877028094027087401 : Int) * 630981841587770673102553935595518580389573539321589560877927306985079334122240415094210319485054881 * 5011920982425010114634121 := rfl
  have hBridge15 : (q11EdgeS004G003082F03LogP4 * (q11EdgeS004G003082F03LogY ^ 2)) = N3.frac (9746796748802206718734553013967479920798978301384020701524336544925578956503942649854366877028094027087401) (3162431131382921695952220298748508147082421969692133417829919234807357794380758995186085188135596856389688480272248920194601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3162431131382921695952220298748508147082421969692133417829919234807357794380758995186085188135596856389688480272248920194601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3162431131382921695952220298748508147082421969692133417829919234807357794380758995186085188135596856389688480272248920194601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9746796748802206718734553013967479920798978301384020701524336544925578956503942649854366877028094027087401 : Int) * 3162431131382921695952220298748508147082421969692133417829919234807357794380758995186085188135596856389688480272248920194601 = (9746796748802206718734553013967479920798978301384020701524336544925578956503942649854366877028094027087401 : Int) * 3162431131382921695952220298748508147082421969692133417829919234807357794380758995186085188135596856389688480272248920194601 := rfl
  have hBridge19 : (q11EdgeS004G003082F03LogP4 * (q11EdgeS004G003082F03LogY ^ 2)) = q11EdgeS004G003082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082F03LogY ^ 2) 4 q11EdgeS004G003082F03LogP4 q11EdgeS004G003082F03LogP5 q11EdgeS004G003082F03LogP4_exact hBridge19
theorem q11EdgeS004G003082F03LogP6_exact : (q11EdgeS004G003082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G003082F03LogP6 := by
  have hBridge1 : q11EdgeS004G003082F03LogP6 = N3.frac (15368599447714342800227754166552612267652152967590381572535112295905605799624390810284823924640364669645640154781959759634468081) (15849854942852129142077525903897352500043468146261903220636155790954630199282161824382208820737300137442337455698133379045845188425185030717234580721) := rfl
  have hBridge2 : q11EdgeS004G003082F03LogP5 = N3.frac (9746796748802206718734553013967479920798978301384020701524336544925578956503942649854366877028094027087401) (3162431131382921695952220298748508147082421969692133417829919234807357794380758995186085188135596856389688480272248920194601) := rfl
  have hBridge3 : q11EdgeS004G003082F03LogY = N3.frac (39708747709) (2238732003261) := rfl
  have hInt4 : (2238732003261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2238732003261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5011920982425010114634121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (39708747709 : Int) * (39708747709 : Int) * (5011920982425010114634121 : Int) = (1576784644617012748681 : Int) * 2238732003261 * 2238732003261 := rfl
  have hBridge8 : (q11EdgeS004G003082F03LogY * q11EdgeS004G003082F03LogY) = N3.frac (1576784644617012748681) (5011920982425010114634121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082F03LogY ^ 2) = (q11EdgeS004G003082F03LogY * q11EdgeS004G003082F03LogY) := pow_two q11EdgeS004G003082F03LogY
  have hBridge10 : (q11EdgeS004G003082F03LogY ^ 2) = N3.frac (1576784644617012748681) (5011920982425010114634121) := hBridge9.trans hBridge8
  have hInt11 : (3162431131382921695952220298748508147082421969692133417829919234807357794380758995186085188135596856389688480272248920194601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5011920982425010114634121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15849854942852129142077525903897352500043468146261903220636155790954630199282161824382208820737300137442337455698133379045845188425185030717234580721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9746796748802206718734553013967479920798978301384020701524336544925578956503942649854366877028094027087401 : Int) * (1576784644617012748681 : Int) * (15849854942852129142077525903897352500043468146261903220636155790954630199282161824382208820737300137442337455698133379045845188425185030717234580721 : Int) = (15368599447714342800227754166552612267652152967590381572535112295905605799624390810284823924640364669645640154781959759634468081 : Int) * 3162431131382921695952220298748508147082421969692133417829919234807357794380758995186085188135596856389688480272248920194601 * 5011920982425010114634121 := rfl
  have hBridge15 : (q11EdgeS004G003082F03LogP5 * (q11EdgeS004G003082F03LogY ^ 2)) = N3.frac (15368599447714342800227754166552612267652152967590381572535112295905605799624390810284823924640364669645640154781959759634468081) (15849854942852129142077525903897352500043468146261903220636155790954630199282161824382208820737300137442337455698133379045845188425185030717234580721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15849854942852129142077525903897352500043468146261903220636155790954630199282161824382208820737300137442337455698133379045845188425185030717234580721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15849854942852129142077525903897352500043468146261903220636155790954630199282161824382208820737300137442337455698133379045845188425185030717234580721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15368599447714342800227754166552612267652152967590381572535112295905605799624390810284823924640364669645640154781959759634468081 : Int) * 15849854942852129142077525903897352500043468146261903220636155790954630199282161824382208820737300137442337455698133379045845188425185030717234580721 = (15368599447714342800227754166552612267652152967590381572535112295905605799624390810284823924640364669645640154781959759634468081 : Int) * 15849854942852129142077525903897352500043468146261903220636155790954630199282161824382208820737300137442337455698133379045845188425185030717234580721 := rfl
  have hBridge19 : (q11EdgeS004G003082F03LogP5 * (q11EdgeS004G003082F03LogY ^ 2)) = q11EdgeS004G003082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082F03LogY ^ 2) 5 q11EdgeS004G003082F03LogP5 q11EdgeS004G003082F03LogP6 q11EdgeS004G003082F03LogP5_exact hBridge19
def q11EdgeS004G003082F03LogPositive : QI := ⟨((240601590147 : Rat) / 68719476736), ((1924812721177 : Rat) / 549755813888)⟩
theorem q11EdgeS004G003082F03LogPositive_exact : logPos q11EdgeS004G003082F03LogArgument q11EdgeS004G003082F03LogK = q11EdgeS004G003082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G003082F03LogArgument q11EdgeS004G003082F03LogK q11EdgeS004G003082F03LogDown q11EdgeS004G003082F03LogUp q11EdgeS004G003082F03LogY q11EdgeS004G003082F03LogH0 q11EdgeS004G003082F03LogP6 q11EdgeS004G003082F03LogPositive
    q11EdgeS004G003082F03LogDown_exact q11EdgeS004G003082F03LogUp_exact q11EdgeS004G003082F03LogY_exact q11EdgeS004G003082F03LogH0_exact q11EdgeS004G003082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082F03LogDown = N3.frac (1139220375485) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G003082F03LogUp = N3.frac (569610187743) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G003082F03LogY = N3.frac (39708747709) (2238732003261) := rfl
  have hBridge7 : q11EdgeS004G003082F03LogH0 = N3.frac (405887897135895516234013858547816957833470652173942956353787858705895820427554168772309208267102094112810810296599432923646884) (405845328527474950980534938339391878875577486110490455288172968466944250278864071048880932477401596570010021634938611424973795) := rfl
  have hBridge8 : q11EdgeS004G003082F03LogP6 = N3.frac (15368599447714342800227754166552612267652152967590381572535112295905605799624390810284823924640364669645640154781959759634468081) (15849854942852129142077525903897352500043468146261903220636155790954630199282161824382208820737300137442337455698133379045845188425185030717234580721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1139220375485 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1139220375484 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G003082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2238732003261 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2238732003260 rfl
  have hInt15 : (0 : Int) * 2238732003261 ≤ (39708747709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39708747709 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G003082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2238732003261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (405845328527474950980534938339391878875577486110490455288172968466944250278864071048880932477401596570010021634938611424973795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (908578925348432668286650758725947893703636253648368700154511420736671085486007119666779043417398951901178282169632067984189245884779545495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (39708747709 : Int) * (405887897135895516234013858547816957833470652173942956353787858705895820427554168772309208267102094112810810296599432923646884 : Int) * (908578925348432668286650758725947893703636253648368700154511420736671085486007119666779043417398951901178282169632067984189245884779545495 : Int) = (16117300105505818741920770113484876691321177363030793237610160627859756364195316999710832616415894139671178650915526342597562376959988756 : Int) * 2238732003261 * 405845328527474950980534938339391878875577486110490455288172968466944250278864071048880932477401596570010021634938611424973795 := rfl
  have hBridge21 : (q11EdgeS004G003082F03LogY * q11EdgeS004G003082F03LogH0) = N3.frac (16117300105505818741920770113484876691321177363030793237610160627859756364195316999710832616415894139671178650915526342597562376959988756) (908578925348432668286650758725947893703636253648368700154511420736671085486007119666779043417398951901178282169632067984189245884779545495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (908578925348432668286650758725947893703636253648368700154511420736671085486007119666779043417398951901178282169632067984189245884779545495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (908578925348432668286650758725947893703636253648368700154511420736671085486007119666779043417398951901178282169632067984189245884779545495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (16117300105505818741920770113484876691321177363030793237610160627859756364195316999710832616415894139671178650915526342597562376959988756 : Int) * (908578925348432668286650758725947893703636253648368700154511420736671085486007119666779043417398951901178282169632067984189245884779545495 : Int) = (32234600211011637483841540226969753382642354726061586475220321255719512728390633999421665232831788279342357301831052685195124753919977512 : Int) * 1 * 908578925348432668286650758725947893703636253648368700154511420736671085486007119666779043417398951901178282169632067984189245884779545495 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G003082F03LogY * q11EdgeS004G003082F03LogH0)) = N3.frac (32234600211011637483841540226969753382642354726061586475220321255719512728390633999421665232831788279342357301831052685195124753919977512) (908578925348432668286650758725947893703636253648368700154511420736671085486007119666779043417398951901178282169632067984189245884779545495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2238732003261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (15849854942852129142077525903897352500043468146261903220636155790954630199282161824382208820737300137442337455698133379045845188425185030717234580721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (35483577507607609747142296854198739729736580032658952745901288728689945209602401785281960826977240375720894765069455978969676039441992493642184392535587739731181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39708747709 : Int) * (15368599447714342800227754166552612267652152967590381572535112295905605799624390810284823924640364669645640154781959759634468081 : Int) * (35483577507607609747142296854198739729736580032658952745901288728689945209602401785281960826977240375720894765069455978969676039441992493642184392535587739731181 : Int) = (610267838109965574954984477939311246811097723960722115518839457702099454376092141648418155655031469224715855338036549999915375088842376429 : Int) * 2238732003261 * 15849854942852129142077525903897352500043468146261903220636155790954630199282161824382208820737300137442337455698133379045845188425185030717234580721 := rfl
  have hBridge31 : (q11EdgeS004G003082F03LogY * q11EdgeS004G003082F03LogP6) = N3.frac (610267838109965574954984477939311246811097723960722115518839457702099454376092141648418155655031469224715855338036549999915375088842376429) (35483577507607609747142296854198739729736580032658952745901288728689945209602401785281960826977240375720894765069455978969676039441992493642184392535587739731181) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2238732003261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2238732003261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5011920982425010114634121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (39708747709 : Int) * (39708747709 : Int) * (5011920982425010114634121 : Int) = (1576784644617012748681 : Int) * 2238732003261 * 2238732003261 := rfl
  have hBridge36 : (q11EdgeS004G003082F03LogY * q11EdgeS004G003082F03LogY) = N3.frac (1576784644617012748681) (5011920982425010114634121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G003082F03LogY ^ 2) = (q11EdgeS004G003082F03LogY * q11EdgeS004G003082F03LogY) := pow_two q11EdgeS004G003082F03LogY
  have hBridge38 : (q11EdgeS004G003082F03LogY ^ 2) = N3.frac (1576784644617012748681) (5011920982425010114634121) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5011920982425010114634121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5011920982425010114634121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5011920982425010114634121 - (1576784644617012748681 : Int) * 1) * (5011920982425010114634121 : Int) = (5010344197780393101885440 : Int) * 1 * 5011920982425010114634121 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G003082F03LogY ^ 2)) = N3.frac (5010344197780393101885440) (5011920982425010114634121) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (35483577507607609747142296854198739729736580032658952745901288728689945209602401785281960826977240375720894765069455978969676039441992493642184392535587739731181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5011920982425010114634121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (35472414131260243234719347226254338494983875909122284955562675310598976884903301885088339127468637526524840248022259957900910791658035916139993765725450629283840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5010344197780393101885440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (610267838109965574954984477939311246811097723960722115518839457702099454376092141648418155655031469224715855338036549999915375088842376429 : Int) * 5011920982425010114634121 * (35472414131260243234719347226254338494983875909122284955562675310598976884903301885088339127468637526524840248022259957900910791658035916139993765725450629283840 : Int) = (610267838109965574954984477939311246811097723960722115518839457702099454376092141648418155655031469224715855338036549999915375088842376429 : Int) * 35483577507607609747142296854198739729736580032658952745901288728689945209602401785281960826977240375720894765069455978969676039441992493642184392535587739731181 * (5010344197780393101885440 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G003082F03LogY * q11EdgeS004G003082F03LogP6) / ((1 : Rat) - (q11EdgeS004G003082F03LogY ^ 2))) = N3.frac (610267838109965574954984477939311246811097723960722115518839457702099454376092141648418155655031469224715855338036549999915375088842376429) (35472414131260243234719347226254338494983875909122284955562675310598976884903301885088339127468637526524840248022259957900910791658035916139993765725450629283840) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (35472414131260243234719347226254338494983875909122284955562675310598976884903301885088339127468637526524840248022259957900910791658035916139993765725450629283840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (17736207065630121617359673613127169247491937954561142477781337655299488442451650942544169563734318763262420124011129978950455395829017958069996882862725314641920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (610267838109965574954984477939311246811097723960722115518839457702099454376092141648418155655031469224715855338036549999915375088842376429 : Int) * (17736207065630121617359673613127169247491937954561142477781337655299488442451650942544169563734318763262420124011129978950455395829017958069996882862725314641920 : Int) = (610267838109965574954984477939311246811097723960722115518839457702099454376092141648418155655031469224715855338036549999915375088842376429 : Int) * 1 * 35472414131260243234719347226254338494983875909122284955562675310598976884903301885088339127468637526524840248022259957900910791658035916139993765725450629283840 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G003082F03LogY * q11EdgeS004G003082F03LogP6) / ((1 : Rat) - (q11EdgeS004G003082F03LogY ^ 2)))) = N3.frac (610267838109965574954984477939311246811097723960722115518839457702099454376092141648418155655031469224715855338036549999915375088842376429) (17736207065630121617359673613127169247491937954561142477781337655299488442451650942544169563734318763262420124011129978950455395829017958069996882862725314641920) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS004G003082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS004G003082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G003082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G003082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((569610187743 : Int) * 1099511627776 - (1139220375485 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G003082F03LogUp - q11EdgeS004G003082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1139220375485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1139220375485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1139220375485 : Int) = (1 : Int) * 1099511627776 * (1139220375485 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G003082F03LogUp - q11EdgeS004G003082F03LogDown) / q11EdgeS004G003082F03LogDown) = N3.frac (1) (1139220375485) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (908578925348432668286650758725947893703636253648368700154511420736671085486007119666779043417398951901178282169632067984189245884779545495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (17736207065630121617359673613127169247491937954561142477781337655299488442451650942544169563734318763262420124011129978950455395829017958069996882862725314641920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1365687944053519364536694868210792032056879222501207970789162999458060610068777122575901056407542544771206349548857008379185065478834382771389759980429849227427840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((32234600211011637483841540226969753382642354726061586475220321255719512728390633999421665232831788279342357301831052685195124753919977512 : Int) * 17736207065630121617359673613127169247491937954561142477781337655299488442451650942544169563734318763262420124011129978950455395829017958069996882862725314641920 - (610267838109965574954984477939311246811097723960722115518839457702099454376092141648418155655031469224715855338036549999915375088842376429 : Int) * 908578925348432668286650758725947893703636253648368700154511420736671085486007119666779043417398951901178282169632067984189245884779545495) * (1365687944053519364536694868210792032056879222501207970789162999458060610068777122575901056407542544771206349548857008379185065478834382771389759980429849227427840 : Int) = (48451932640503837903955481239769847056511585869856212936337707811782273682088818157297517755548934741678171926208504786416342725915301130447709200883414017082551 : Int) * 908578925348432668286650758725947893703636253648368700154511420736671085486007119666779043417398951901178282169632067984189245884779545495 * 17736207065630121617359673613127169247491937954561142477781337655299488442451650942544169563734318763262420124011129978950455395829017958069996882862725314641920 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G003082F03LogY * q11EdgeS004G003082F03LogH0)) - ((2 : Rat) * ((q11EdgeS004G003082F03LogY * q11EdgeS004G003082F03LogP6) / ((1 : Rat) - (q11EdgeS004G003082F03LogY ^ 2))))) = N3.frac (48451932640503837903955481239769847056511585869856212936337707811782273682088818157297517755548934741678171926208504786416342725915301130447709200883414017082551) (1365687944053519364536694868210792032056879222501207970789162999458060610068777122575901056407542544771206349548857008379185065478834382771389759980429849227427840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G003082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1365687944053519364536694868210792032056879222501207970789162999458060610068777122575901056407542544771206349548857008379185065478834382771389759980429849227427840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (26048430329389941492780587543693390504014572572731170097144374837075435830474417163389226081992007155822875014283313911040974912239730506351275634392353996800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((48451932640503837903955481239769847056511585869856212936337707811782273682088818157297517755548934741678171926208504786416342725915301130447709200883414017082551 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 1365687944053519364536694868210792032056879222501207970789162999458060610068777122575901056407542544771206349548857008379185065478834382771389759980429849227427840) * (26048430329389941492780587543693390504014572572731170097144374837075435830474417163389226081992007155822875014283313911040974912239730506351275634392353996800000000000000000000 : Int) = (91201127478933910616389049191669171984558652059555388767255357270894743755022219067874989348468082970067943712008564320472866372635288761422182309809927092607541269283861186203 : Int) * 1365687944053519364536694868210792032056879222501207970789162999458060610068777122575901056407542544771206349548857008379185065478834382771389759980429849227427840 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G003082F03LogY * q11EdgeS004G003082F03LogH0)) - ((2 : Rat) * ((q11EdgeS004G003082F03LogY * q11EdgeS004G003082F03LogP6) / ((1 : Rat) - (q11EdgeS004G003082F03LogY ^ 2))))) + ((q11EdgeS004G003082F03LogK : Rat) * L2.lo)) = N3.frac (91201127478933910616389049191669171984558652059555388767255357270894743755022219067874989348468082970067943712008564320472866372635288761422182309809927092607541269283861186203) (26048430329389941492780587543693390504014572572731170097144374837075435830474417163389226081992007155822875014283313911040974912239730506351275634392353996800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (908578925348432668286650758725947893703636253648368700154511420736671085486007119666779043417398951901178282169632067984189245884779545495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (17736207065630121617359673613127169247491937954561142477781337655299488442451650942544169563734318763262420124011129978950455395829017958069996882862725314641920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1365687944053519364536694868210792032056879222501207970789162999458060610068777122575901056407542544771206349548857008379185065478834382771389759980429849227427840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((32234600211011637483841540226969753382642354726061586475220321255719512728390633999421665232831788279342357301831052685195124753919977512 : Int) * 17736207065630121617359673613127169247491937954561142477781337655299488442451650942544169563734318763262420124011129978950455395829017958069996882862725314641920 + (610267838109965574954984477939311246811097723960722115518839457702099454376092141648418155655031469224715855338036549999915375088842376429 : Int) * 908578925348432668286650758725947893703636253648368700154511420736671085486007119666779043417398951901178282169632067984189245884779545495) * (1365687944053519364536694868210792032056879222501207970789162999458060610068777122575901056407542544771206349548857008379185065478834382771389759980429849227427840 : Int) = (48451932640503837904049462486838781755054653479458866868346616861272224887878719433783641071522852931492028322179379632676948967637358759147696168647095743052617 : Int) * 908578925348432668286650758725947893703636253648368700154511420736671085486007119666779043417398951901178282169632067984189245884779545495 * 17736207065630121617359673613127169247491937954561142477781337655299488442451650942544169563734318763262420124011129978950455395829017958069996882862725314641920 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G003082F03LogY * q11EdgeS004G003082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G003082F03LogY * q11EdgeS004G003082F03LogP6) / ((1 : Rat) - (q11EdgeS004G003082F03LogY ^ 2))))) = N3.frac (48451932640503837904049462486838781755054653479458866868346616861272224887878719433783641071522852931492028322179379632676948967637358759147696168647095743052617) (1365687944053519364536694868210792032056879222501207970789162999458060610068777122575901056407542544771206349548857008379185065478834382771389759980429849227427840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1365687944053519364536694868210792032056879222501207970789162999458060610068777122575901056407542544771206349548857008379185065478834382771389759980429849227427840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1139220375485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1365687944053519364536694868210792032056879222501207970789162999458060610068777122575901056407542544771206349548857008379185065478834382771389759980429849227427840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((48451932640503837904049462486838781755054653479458866868346616861272224887878719433783641071522852931492028322179379632676948967637358759147696168647095743052617 : Int) * 1139220375485 + (1 : Int) * 1365687944053519364536694868210792032056879222501207970789162999458060610068777122575901056407542544771206349548857008379185065478834382771389759980429849227427840) * (1365687944053519364536694868210792032056879222501207970789162999458060610068777122575901056407542544771206349548857008379185065478834382771389759980429849227427840 : Int) = (48451932641702629615856851276132610269492244364852439330641566007152900225787710985293520114981507469978574521465212668181802878066524774476985609539236020255561 : Int) * 1365687944053519364536694868210792032056879222501207970789162999458060610068777122575901056407542544771206349548857008379185065478834382771389759980429849227427840 * 1139220375485 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G003082F03LogY * q11EdgeS004G003082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G003082F03LogY * q11EdgeS004G003082F03LogP6) / ((1 : Rat) - (q11EdgeS004G003082F03LogY ^ 2))))) + ((q11EdgeS004G003082F03LogUp - q11EdgeS004G003082F03LogDown) / q11EdgeS004G003082F03LogDown)) = N3.frac (48451932641702629615856851276132610269492244364852439330641566007152900225787710985293520114981507469978574521465212668181802878066524774476985609539236020255561) (1365687944053519364536694868210792032056879222501207970789162999458060610068777122575901056407542544771206349548857008379185065478834382771389759980429849227427840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G003082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1365687944053519364536694868210792032056879222501207970789162999458060610068777122575901056407542544771206349548857008379185065478834382771389759980429849227427840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (26048430329389941492780587543693390504014572572731170097144374837075435830474417163389226081992007155822875014283313911040974912239730506351275634392353996800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((48451932641702629615856851276132610269492244364852439330641566007152900225787710985293520114981507469978574521465212668181802878066524774476985609539236020255561 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 1365687944053519364536694868210792032056879222501207970789162999458060610068777122575901056407542544771206349548857008379185065478834382771389759980429849227427840) * (26048430329389941492780587543693390504014572572731170097144374837075435830474417163389226081992007155822875014283313911040974912239730506351275634392353996800000000000000000000 : Int) = (91201127478956775753846511688553143390268188284608225882630652038424739986056396997281847895865247473950922301587086442009531180906611177459268829738859166525501604059826862437 : Int) * 1365687944053519364536694868210792032056879222501207970789162999458060610068777122575901056407542544771206349548857008379185065478834382771389759980429849227427840 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G003082F03LogY * q11EdgeS004G003082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G003082F03LogY * q11EdgeS004G003082F03LogP6) / ((1 : Rat) - (q11EdgeS004G003082F03LogY ^ 2))))) + ((q11EdgeS004G003082F03LogUp - q11EdgeS004G003082F03LogDown) / q11EdgeS004G003082F03LogDown)) + ((q11EdgeS004G003082F03LogK : Rat) * L2.hi)) = N3.frac (91201127478956775753846511688553143390268188284608225882630652038424739986056396997281847895865247473950922301587086442009531180906611177459268829738859166525501604059826862437) (26048430329389941492780587543693390504014572572731170097144374837075435830474417163389226081992007155822875014283313911040974912239730506351275634392353996800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (26048430329389941492780587543693390504014572572731170097144374837075435830474417163389226081992007155822875014283313911040974912239730506351275634392353996800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3849625442352 : Int) * 26048430329389941492780587543693390504014572572731170097144374837075435830474417163389226081992007155822875014283313911040974912239730506351275634392353996800000000000000000000 ≤ (91201127478933910616389049191669171984558652059555388767255357270894743755022219067874989348468082970067943712008564320472866372635288761422182309809927092607541269283861186203 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16100625506342442663978760344404690791723020319475086592894105163622007735264452373387229838644856686869681412328404088551999269304174666199291099025604849795362648486762774528 rfl
  have hInt114 : (91201127478933910616389049191669171984558652059555388767255357270894743755022219067874989348468082970067943712008564320472866372635288761422182309809927092607541269283861186203 : Int) * 1099511627776 < ((3849625442352 : Int)+1) * 26048430329389941492780587543693390504014572572731170097144374837075435830474417163389226081992007155822875014283313911040974912239730506351275634392353996800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9947804823047498828801827199288699712291552253256083504250269673453428095209964790001996243347150468953193601954909822488975642935555840151984535366749147004637351513237225471 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G003082F03LogY * q11EdgeS004G003082F03LogH0)) - ((2 : Rat) * ((q11EdgeS004G003082F03LogY * q11EdgeS004G003082F03LogP6) / ((1 : Rat) - (q11EdgeS004G003082F03LogY ^ 2))))) + ((q11EdgeS004G003082F03LogK : Rat) * L2.lo))) = N3.frac (3849625442352) 1099511627776 := root129_rdn_cert (3849625442352 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (26048430329389941492780587543693390504014572572731170097144374837075435830474417163389226081992007155822875014283313911040974912239730506351275634392353996800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3849625442354 : Int)-1) * 26048430329389941492780587543693390504014572572731170097144374837075435830474417163389226081992007155822875014283313911040974912239730506351275634392353996800000000000000000000 < (91201127478956775753846511688553143390268188284608225882630652038424739986056396997281847895865247473950922301587086442009531180906611177459268829738859166525501604059826862437 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15192679682129081078566900895842375341591656080022583478471397218080514956938294837233195387874111177884294017248319986007682674118530871455183895505372424319283606836700250111 rfl
  have hInt118 : (91201127478956775753846511688553143390268188284608225882630652038424739986056396997281847895865247473950922301587086442009531180906611177459268829738859166525501604059826862437 : Int) * 1099511627776 ≤ (3849625442354 : Int) * 26048430329389941492780587543693390504014572572731170097144374837075435830474417163389226081992007155822875014283313911040974912239730506351275634392353996800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10855750647260860414213686647851015162422916492708586618672977618994920873536122326156030694117895977938580997034993925033292238121199634896091738886981572480716393163299749888 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G003082F03LogY * q11EdgeS004G003082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G003082F03LogY * q11EdgeS004G003082F03LogP6) / ((1 : Rat) - (q11EdgeS004G003082F03LogY ^ 2))))) + ((q11EdgeS004G003082F03LogUp - q11EdgeS004G003082F03LogDown) / q11EdgeS004G003082F03LogDown)) + ((q11EdgeS004G003082F03LogK : Rat) * L2.hi))) = N3.frac (3849625442354) 1099511627776 := root129_rup_cert (3849625442354 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G003082F03LogPositive.lo = N3.frac (240601590147) (68719476736) := rfl
  have hBridge121 : q11EdgeS004G003082F03LogPositive.hi = N3.frac (1924812721177) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3849625442352 : Int) * 68719476736 = (240601590147 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G003082F03LogY * q11EdgeS004G003082F03LogH0)) - ((2 : Rat) * ((q11EdgeS004G003082F03LogY * q11EdgeS004G003082F03LogP6) / ((1 : Rat) - (q11EdgeS004G003082F03LogY ^ 2))))) + ((q11EdgeS004G003082F03LogK : Rat) * L2.lo))) = q11EdgeS004G003082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3849625442354 : Int) * 549755813888 = (1924812721177 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G003082F03LogY * q11EdgeS004G003082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G003082F03LogY * q11EdgeS004G003082F03LogP6) / ((1 : Rat) - (q11EdgeS004G003082F03LogY ^ 2))))) + ((q11EdgeS004G003082F03LogUp - q11EdgeS004G003082F03LogDown) / q11EdgeS004G003082F03LogDown)) + ((q11EdgeS004G003082F03LogK : Rat) * L2.hi))) = q11EdgeS004G003082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G003082F03LogValue : QI := ⟨((240601590147 : Rat) / 68719476736), ((1924812721177 : Rat) / 549755813888)⟩
theorem q11EdgeS004G003082F03LogValue_exact : logI q11EdgeS004G003082F03LogArgument = q11EdgeS004G003082F03LogValue := by
  refine q11LogI082_exact q11EdgeS004G003082F03LogArgument q11EdgeS004G003082F03LogK q11EdgeS004G003082F03LogPositive q11EdgeS004G003082F03LogValue q11EdgeS004G003082F03LogK_exact q11EdgeS004G003082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082F03LogArgument = N3.frac (1531959338835280927992203440051537640910681) (46205039170185988452510448291542025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (46205039170185988452510448291542025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46205039170185988452510448291542024999999 rfl
  have hInt7 : (0 : Int) * 46205039170185988452510448291542025000000 < (1531959338835280927992203440051537640910681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1531959338835280927992203440051537640910680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G003082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G003082F03LogPositive.lo = N3.frac (240601590147) (68719476736) := rfl
  have hBridge10 : q11EdgeS004G003082F03LogPositive.hi = N3.frac (1924812721177) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G003082F03LogValue.lo = N3.frac (240601590147) (68719476736) := rfl
  have hBridge12 : q11EdgeS004G003082F03LogValue.hi = N3.frac (1924812721177) (549755813888) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (240601590147 : Int) * 68719476736 = (240601590147 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS004G003082F03LogPositive.lo = q11EdgeS004G003082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1924812721177 : Int) * 549755813888 = (1924812721177 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G003082F03LogPositive.hi = q11EdgeS004G003082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G003082F03AtanMagnitude : Rat := ((410457161234387518903 : Rat) / 41744737470000000000)
def q11EdgeS004G003082F03AtanReduced : Rat := ((41744737470000000000 : Rat) / 410457161234387518903)
def q11EdgeS004G003082F03AtanRatio : Rat := ((41744737470000000000 : Rat) / 410457161234387518903)
def q11EdgeS004G003082F03AtanDown : Rat := ((55911832685 : Rat) / 549755813888)
def q11EdgeS004G003082F03AtanUp : Rat := ((111823665371 : Rat) / 1099511627776)
def q11EdgeS004G003082F03AtanIndex : Nat := 0
theorem q11EdgeS004G003082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G003082F03AtanArgument = q11EdgeS004G003082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G003082F03AtanArgument = N3.frac (410457161234387518903) (41744737470000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (41744737470000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41744737469999999999 rfl
  have hInt5 : (0 : Int) * 41744737470000000000 ≤ (410457161234387518903 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 410457161234387518903 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G003082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G003082F03AtanMagnitude = N3.frac (410457161234387518903) (41744737470000000000) := rfl
  have hInt8 : (41744737470000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (41744737470000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (410457161234387518903 : Int) * 41744737470000000000 = (410457161234387518903 : Int) * 41744737470000000000 := rfl
  have hBridge11 : q11EdgeS004G003082F03AtanArgument = q11EdgeS004G003082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G003082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G003082F03AtanMagnitude = q11EdgeS004G003082F03AtanReduced := by
  have hBridge1 : q11EdgeS004G003082F03AtanMagnitude = N3.frac (410457161234387518903) (41744737470000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (41744737470000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41744737469999999999 rfl
  have hInt5 : (1 : Int) * 41744737470000000000 < (410457161234387518903 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 368712423764387518902 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G003082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (41744737470000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (410457161234387518903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (410457161234387518903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 41744737470000000000 * (410457161234387518903 : Int) = (41744737470000000000 : Int) * 1 * (410457161234387518903 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G003082F03AtanMagnitude) = N3.frac (41744737470000000000) (410457161234387518903) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G003082F03AtanReduced = N3.frac (41744737470000000000) (410457161234387518903) := rfl
  have hInt14 : (410457161234387518903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (410457161234387518903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (41744737470000000000 : Int) * 410457161234387518903 = (41744737470000000000 : Int) * 410457161234387518903 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G003082F03AtanMagnitude) = q11EdgeS004G003082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G003082F03AtanIndex_exact : atIdx q11EdgeS004G003082F03AtanReduced = q11EdgeS004G003082F03AtanIndex := by
  have hBridge1 : q11EdgeS004G003082F03AtanReduced = N3.frac (41744737470000000000) (410457161234387518903) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (410457161234387518903 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 410457161234387518902 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (41744737470000000000 : Int) * 8 < (1 : Int) * 410457161234387518903 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76499261474387518902 rfl
  have hBridge13 : q11EdgeS004G003082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS004G003082F03AtanIndex]
theorem q11EdgeS004G003082F03AtanRatio_exact : (q11EdgeS004G003082F03AtanReduced - (q11EdgeS004G003082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G003082F03AtanReduced * ((q11EdgeS004G003082F03AtanIndex : Rat) / 4)) = q11EdgeS004G003082F03AtanRatio := by
  have hBridge1 : q11EdgeS004G003082F03AtanReduced = N3.frac (41744737470000000000) (410457161234387518903) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS004G003082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS004G003082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS004G003082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G003082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (410457161234387518903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (410457161234387518903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((41744737470000000000 : Int) * 1 - (0 : Int) * 410457161234387518903) * (410457161234387518903 : Int) = (41744737470000000000 : Int) * 410457161234387518903 * 1 := rfl
  have hBridge16 : (q11EdgeS004G003082F03AtanReduced - ((q11EdgeS004G003082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (41744737470000000000) (410457161234387518903) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (410457161234387518903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (41744737470000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 410457161234387518903 * 1 := rfl
  have hBridge22 : (q11EdgeS004G003082F03AtanReduced * ((q11EdgeS004G003082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G003082F03AtanReduced * ((q11EdgeS004G003082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (410457161234387518903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (410457161234387518903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (41744737470000000000 : Int) * 1 * (410457161234387518903 : Int) = (41744737470000000000 : Int) * 410457161234387518903 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G003082F03AtanReduced - ((q11EdgeS004G003082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G003082F03AtanReduced * ((q11EdgeS004G003082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (41744737470000000000) (410457161234387518903) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G003082F03AtanRatio = N3.frac (41744737470000000000) (410457161234387518903) := rfl
  have hInt35 : (410457161234387518903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (410457161234387518903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (41744737470000000000 : Int) * 410457161234387518903 = (41744737470000000000 : Int) * 410457161234387518903 := rfl
  have hBridge38 : ((q11EdgeS004G003082F03AtanReduced - ((q11EdgeS004G003082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G003082F03AtanReduced * ((q11EdgeS004G003082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G003082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G003082F03AtanDown_exact : rdn q11EdgeS004G003082F03AtanRatio = q11EdgeS004G003082F03AtanDown := by
  have hBridge1 : q11EdgeS004G003082F03AtanRatio = N3.frac (41744737470000000000) (410457161234387518903) := rfl
  have hInt2 : 0 < (410457161234387518903 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (111823665370 : Int) * 410457161234387518903 ≤ (41744737470000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 127193916006378510890 rfl
  have hInt4 : (41744737470000000000 : Int) * 1099511627776 < ((111823665370 : Int)+1) * 410457161234387518903 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 283263245228009008012 rfl
  have hBridge5 : (rdn q11EdgeS004G003082F03AtanRatio) = N3.frac (111823665370) 1099511627776 := root129_rdn_cert (111823665370 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G003082F03AtanDown = N3.frac (55911832685) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (111823665370 : Int) * 549755813888 = (55911832685 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G003082F03AtanRatio) = q11EdgeS004G003082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G003082F03AtanUp_exact : rup q11EdgeS004G003082F03AtanRatio = q11EdgeS004G003082F03AtanUp := by
  have hBridge1 : q11EdgeS004G003082F03AtanRatio = N3.frac (41744737470000000000) (410457161234387518903) := rfl
  have hInt2 : 0 < (410457161234387518903 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((111823665371 : Int)-1) * 410457161234387518903 < (41744737470000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127193916006378510889 rfl
  have hInt4 : (41744737470000000000 : Int) * 1099511627776 ≤ (111823665371 : Int) * 410457161234387518903 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 283263245228009008013 rfl
  have hBridge5 : (rup q11EdgeS004G003082F03AtanRatio) = N3.frac (111823665371) 1099511627776 := root129_rup_cert (111823665371 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G003082F03AtanUp = N3.frac (111823665371) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (111823665371 : Int) * 1099511627776 = (111823665371 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G003082F03AtanRatio) = q11EdgeS004G003082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G003082F03AtanH0 : Rat := ((1741569606562499806469605165414753148868615096148403061671174033976840744498218358756668080475868987715317703873117149257 : Rat) / (693 * 2 ^ 390))
def q11EdgeS004G003082F03AtanH1 : Rat := ((1915520611082790248894316925361591622509700088850632947165303047059074898069788385821347000858911 : Rat) / (693 * 2 ^ 312))
def q11EdgeS004G003082F03AtanH2 : Rat := ((18991419641429986678952942133939499490424592871720501378110045755071124637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G003082F03AtanH3 : Rat := ((8970906249966713699733017627979918652088699432239 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G003082F03AtanH4 : Rat := ((3296410806632471321658959 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G003082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G003082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G003082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G003082F03AtanP1 : Rat := ((3126133034195434309225 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G003082F03AtanP2 : Rat := ((9772707747487952456128681446522252920100625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G003082F03AtanP3 : Rat := ((30550784522959741078013420542109270245840676694576854764365765625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G003082F03AtanP4 : Rat := ((95505816717811049505590983202088387432082390770795352909915289893561129800160125390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G003082F03AtanP5 : Rat := ((298563888599363691346852199494785057316711915773463268828951118977737180100256129651019822806356180166015625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G003082F03AtanP6 : Rat := ((933350434968316454227521108549123847893791731827392810579319764137065045900122972709532932807695739373979170482711159492431640625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G003082F03AtanH6_exact : hsum (-q11EdgeS004G003082F03AtanDown ^ 2) 6 0 = q11EdgeS004G003082F03AtanH6 := by
  have hBridge1 : q11EdgeS004G003082F03AtanDown = N3.frac (55911832685) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55911832685 : Int) * (55911832685 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3126133034195434309225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G003082F03AtanDown * q11EdgeS004G003082F03AtanDown) = N3.frac (3126133034195434309225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082F03AtanDown ^ 2) = (q11EdgeS004G003082F03AtanDown * q11EdgeS004G003082F03AtanDown) := pow_two q11EdgeS004G003082F03AtanDown
  have hBridge8 : (q11EdgeS004G003082F03AtanDown ^ 2) = N3.frac (3126133034195434309225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082F03AtanDown ^ 2)) = N3.frac (-3126133034195434309225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3126133034195434309225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G003082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G003082F03AtanH5_exact : hsum (-q11EdgeS004G003082F03AtanDown ^ 2) 5 1 = q11EdgeS004G003082F03AtanH5 := by
  have hBridge1 : q11EdgeS004G003082F03AtanDown = N3.frac (55911832685) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55911832685 : Int) * (55911832685 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3126133034195434309225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G003082F03AtanDown * q11EdgeS004G003082F03AtanDown) = N3.frac (3126133034195434309225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082F03AtanDown ^ 2) = (q11EdgeS004G003082F03AtanDown * q11EdgeS004G003082F03AtanDown) := pow_two q11EdgeS004G003082F03AtanDown
  have hBridge8 : (q11EdgeS004G003082F03AtanDown ^ 2) = N3.frac (3126133034195434309225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082F03AtanDown ^ 2)) = N3.frac (-3126133034195434309225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3126133034195434309225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3126133034195434309225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G003082F03AtanDown ^ 2)) * q11EdgeS004G003082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G003082F03AtanDown ^ 2)) * q11EdgeS004G003082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G003082F03AtanDown ^ 2)) * q11EdgeS004G003082F03AtanH6)) = q11EdgeS004G003082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082F03AtanDown ^ 2) 5 0 q11EdgeS004G003082F03AtanH6 q11EdgeS004G003082F03AtanH5 q11EdgeS004G003082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e9ba4332af1675f1 : q11EdgeS004G003082F03AtanH4 = N3.frac (3296410806632471321658959) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G003082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082F03AtanH4_exact : hsum (-q11EdgeS004G003082F03AtanDown ^ 2) 4 2 = q11EdgeS004G003082F03AtanH4 := by
  have hBridge1 : q11EdgeS004G003082F03AtanDown = N3.frac (55911832685) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55911832685 : Int) * (55911832685 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3126133034195434309225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G003082F03AtanDown * q11EdgeS004G003082F03AtanDown) = N3.frac (3126133034195434309225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082F03AtanDown ^ 2) = (q11EdgeS004G003082F03AtanDown * q11EdgeS004G003082F03AtanDown) := pow_two q11EdgeS004G003082F03AtanDown
  have hBridge8 : (q11EdgeS004G003082F03AtanDown ^ 2) = N3.frac (3126133034195434309225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082F03AtanDown ^ 2)) = N3.frac (-3126133034195434309225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3126133034195434309225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082F03AtanH4 = N3.frac (3296410806632471321658959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e9ba4332af1675f1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3126133034195434309225 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-3126133034195434309225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G003082F03AtanDown ^ 2)) * q11EdgeS004G003082F03AtanH5) = N3.frac (-3126133034195434309225) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-3126133034195434309225 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3296410806632471321658959 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G003082F03AtanDown ^ 2)) * q11EdgeS004G003082F03AtanH5)) = N3.frac (3296410806632471321658959) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3296410806632471321658959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3296410806632471321658959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G003082F03AtanDown ^ 2)) * q11EdgeS004G003082F03AtanH5)) = q11EdgeS004G003082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082F03AtanDown ^ 2) 4 1 q11EdgeS004G003082F03AtanH5 q11EdgeS004G003082F03AtanH4 q11EdgeS004G003082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f0beb685b6118208 : q11EdgeS004G003082F03AtanH3 = N3.frac (8970906249966713699733017627979918652088699432239) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G003082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082F03AtanH3_exact : hsum (-q11EdgeS004G003082F03AtanDown ^ 2) 3 3 = q11EdgeS004G003082F03AtanH3 := by
  have hBridge1 : q11EdgeS004G003082F03AtanDown = N3.frac (55911832685) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55911832685 : Int) * (55911832685 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3126133034195434309225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G003082F03AtanDown * q11EdgeS004G003082F03AtanDown) = N3.frac (3126133034195434309225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082F03AtanDown ^ 2) = (q11EdgeS004G003082F03AtanDown * q11EdgeS004G003082F03AtanDown) := pow_two q11EdgeS004G003082F03AtanDown
  have hBridge8 : (q11EdgeS004G003082F03AtanDown ^ 2) = N3.frac (3126133034195434309225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082F03AtanDown ^ 2)) = N3.frac (-3126133034195434309225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3126133034195434309225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082F03AtanH3 = N3.frac (8970906249966713699733017627979918652088699432239) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f0beb685b6118208
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082F03AtanH4 = N3.frac (3296410806632471321658959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e9ba4332af1675f1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3126133034195434309225 : Int) * (3296410806632471321658959 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-10305018716892586664611753493154647433197596775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G003082F03AtanDown ^ 2)) * q11EdgeS004G003082F03AtanH4) = N3.frac (-10305018716892586664611753493154647433197596775) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-10305018716892586664611753493154647433197596775 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8970906249966713699733017627979918652088699432239 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G003082F03AtanDown ^ 2)) * q11EdgeS004G003082F03AtanH4)) = N3.frac (8970906249966713699733017627979918652088699432239) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8970906249966713699733017627979918652088699432239 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8970906249966713699733017627979918652088699432239 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G003082F03AtanDown ^ 2)) * q11EdgeS004G003082F03AtanH4)) = q11EdgeS004G003082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082F03AtanDown ^ 2) 3 2 q11EdgeS004G003082F03AtanH4 q11EdgeS004G003082F03AtanH3 q11EdgeS004G003082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_66c820a72ce107f6 : q11EdgeS004G003082F03AtanH2 = N3.frac (18991419641429986678952942133939499490424592871720501378110045755071124637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G003082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082F03AtanH2_exact : hsum (-q11EdgeS004G003082F03AtanDown ^ 2) 2 4 = q11EdgeS004G003082F03AtanH2 := by
  have hBridge1 : q11EdgeS004G003082F03AtanDown = N3.frac (55911832685) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55911832685 : Int) * (55911832685 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3126133034195434309225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G003082F03AtanDown * q11EdgeS004G003082F03AtanDown) = N3.frac (3126133034195434309225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082F03AtanDown ^ 2) = (q11EdgeS004G003082F03AtanDown * q11EdgeS004G003082F03AtanDown) := pow_two q11EdgeS004G003082F03AtanDown
  have hBridge8 : (q11EdgeS004G003082F03AtanDown ^ 2) = N3.frac (3126133034195434309225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082F03AtanDown ^ 2)) = N3.frac (-3126133034195434309225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3126133034195434309225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082F03AtanH2 = N3.frac (18991419641429986678952942133939499490424592871720501378110045755071124637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_66c820a72ce107f6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082F03AtanH3 = N3.frac (8970906249966713699733017627979918652088699432239) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f0beb685b6118208
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3126133034195434309225 : Int) * (8970906249966713699733017627979918652088699432239 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-28044246374691227963240223258483012753976239827162030560094278660104775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G003082F03AtanDown ^ 2)) * q11EdgeS004G003082F03AtanH3) = N3.frac (-28044246374691227963240223258483012753976239827162030560094278660104775) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-28044246374691227963240223258483012753976239827162030560094278660104775 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (18991419641429986678952942133939499490424592871720501378110045755071124637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G003082F03AtanDown ^ 2)) * q11EdgeS004G003082F03AtanH3)) = N3.frac (18991419641429986678952942133939499490424592871720501378110045755071124637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (18991419641429986678952942133939499490424592871720501378110045755071124637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (18991419641429986678952942133939499490424592871720501378110045755071124637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G003082F03AtanDown ^ 2)) * q11EdgeS004G003082F03AtanH3)) = q11EdgeS004G003082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082F03AtanDown ^ 2) 2 3 q11EdgeS004G003082F03AtanH3 q11EdgeS004G003082F03AtanH2 q11EdgeS004G003082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b7ecbb51bca2197b : q11EdgeS004G003082F03AtanH1 = N3.frac (1915520611082790248894316925361591622509700088850632947165303047059074898069788385821347000858911) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G003082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082F03AtanH1_exact : hsum (-q11EdgeS004G003082F03AtanDown ^ 2) 1 5 = q11EdgeS004G003082F03AtanH1 := by
  have hBridge1 : q11EdgeS004G003082F03AtanDown = N3.frac (55911832685) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55911832685 : Int) * (55911832685 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3126133034195434309225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G003082F03AtanDown * q11EdgeS004G003082F03AtanDown) = N3.frac (3126133034195434309225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082F03AtanDown ^ 2) = (q11EdgeS004G003082F03AtanDown * q11EdgeS004G003082F03AtanDown) := pow_two q11EdgeS004G003082F03AtanDown
  have hBridge8 : (q11EdgeS004G003082F03AtanDown ^ 2) = N3.frac (3126133034195434309225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082F03AtanDown ^ 2)) = N3.frac (-3126133034195434309225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3126133034195434309225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082F03AtanH1 = N3.frac (1915520611082790248894316925361591622509700088850632947165303047059074898069788385821347000858911) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b7ecbb51bca2197b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082F03AtanH2 = N3.frac (18991419641429986678952942133939499490424592871720501378110045755071124637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_66c820a72ce107f6
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3126133034195434309225 : Int) * (18991419641429986678952942133939499490424592871720501378110045755071124637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-11873940861468458266815942314840168401334069994627950716597778749256182615086485488435194775265 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G003082F03AtanDown ^ 2)) * q11EdgeS004G003082F03AtanH2) = N3.frac (-11873940861468458266815942314840168401334069994627950716597778749256182615086485488435194775265) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-11873940861468458266815942314840168401334069994627950716597778749256182615086485488435194775265 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1915520611082790248894316925361591622509700088850632947165303047059074898069788385821347000858911 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G003082F03AtanDown ^ 2)) * q11EdgeS004G003082F03AtanH2)) = N3.frac (1915520611082790248894316925361591622509700088850632947165303047059074898069788385821347000858911) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1915520611082790248894316925361591622509700088850632947165303047059074898069788385821347000858911 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1915520611082790248894316925361591622509700088850632947165303047059074898069788385821347000858911 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G003082F03AtanDown ^ 2)) * q11EdgeS004G003082F03AtanH2)) = q11EdgeS004G003082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082F03AtanDown ^ 2) 1 4 q11EdgeS004G003082F03AtanH2 q11EdgeS004G003082F03AtanH1 q11EdgeS004G003082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f85d867d8d6e917f : q11EdgeS004G003082F03AtanH0 = N3.frac (1741569606562499806469605165414753148868615096148403061671174033976840744498218358756668080475868987715317703873117149257) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G003082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082F03AtanH0_exact : hsum (-q11EdgeS004G003082F03AtanDown ^ 2) 0 6 = q11EdgeS004G003082F03AtanH0 := by
  have hBridge1 : q11EdgeS004G003082F03AtanDown = N3.frac (55911832685) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55911832685 : Int) * (55911832685 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3126133034195434309225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G003082F03AtanDown * q11EdgeS004G003082F03AtanDown) = N3.frac (3126133034195434309225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082F03AtanDown ^ 2) = (q11EdgeS004G003082F03AtanDown * q11EdgeS004G003082F03AtanDown) := pow_two q11EdgeS004G003082F03AtanDown
  have hBridge8 : (q11EdgeS004G003082F03AtanDown ^ 2) = N3.frac (3126133034195434309225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082F03AtanDown ^ 2)) = N3.frac (-3126133034195434309225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3126133034195434309225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082F03AtanH0 = N3.frac (1741569606562499806469605165414753148868615096148403061671174033976840744498218358756668080475868987715317703873117149257) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f85d867d8d6e917f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082F03AtanH1 = N3.frac (1915520611082790248894316925361591622509700088850632947165303047059074898069788385821347000858911) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b7ecbb51bca2197b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3126133034195434309225 : Int) * (1915520611082790248894316925361591622509700088850632947165303047059074898069788385821347000858911 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-5988172259988135553394821106816410614281499975280428945668675088265507511225926280777456460786790785737860752970753975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G003082F03AtanDown ^ 2)) * q11EdgeS004G003082F03AtanH1) = N3.frac (-5988172259988135553394821106816410614281499975280428945668675088265507511225926280777456460786790785737860752970753975) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-5988172259988135553394821106816410614281499975280428945668675088265507511225926280777456460786790785737860752970753975 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1741569606562499806469605165414753148868615096148403061671174033976840744498218358756668080475868987715317703873117149257 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G003082F03AtanDown ^ 2)) * q11EdgeS004G003082F03AtanH1)) = N3.frac (1741569606562499806469605165414753148868615096148403061671174033976840744498218358756668080475868987715317703873117149257) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1741569606562499806469605165414753148868615096148403061671174033976840744498218358756668080475868987715317703873117149257 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1741569606562499806469605165414753148868615096148403061671174033976840744498218358756668080475868987715317703873117149257 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G003082F03AtanDown ^ 2)) * q11EdgeS004G003082F03AtanH1)) = q11EdgeS004G003082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082F03AtanDown ^ 2) 0 5 q11EdgeS004G003082F03AtanH1 q11EdgeS004G003082F03AtanH0 q11EdgeS004G003082F03AtanH1_exact hBridge33
theorem q11EdgeS004G003082F03AtanP0_exact : (q11EdgeS004G003082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G003082F03AtanP0 := by
  have hBridge1 : q11EdgeS004G003082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G003082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a5d28df8f20921a3 : q11EdgeS004G003082F03AtanP1 = N3.frac (3126133034195434309225) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G003082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082F03AtanP1_exact : (q11EdgeS004G003082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G003082F03AtanP1 := by
  have hBridge1 : q11EdgeS004G003082F03AtanP1 = N3.frac (3126133034195434309225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a5d28df8f20921a3
  have hBridge2 : q11EdgeS004G003082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G003082F03AtanDown = N3.frac (55911832685) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (55911832685 : Int) * (55911832685 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3126133034195434309225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G003082F03AtanDown * q11EdgeS004G003082F03AtanDown) = N3.frac (3126133034195434309225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082F03AtanDown ^ 2) = (q11EdgeS004G003082F03AtanDown * q11EdgeS004G003082F03AtanDown) := pow_two q11EdgeS004G003082F03AtanDown
  have hBridge10 : (q11EdgeS004G003082F03AtanDown ^ 2) = N3.frac (3126133034195434309225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3126133034195434309225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3126133034195434309225 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082F03AtanP0 * (q11EdgeS004G003082F03AtanDown ^ 2)) = N3.frac (3126133034195434309225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3126133034195434309225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (3126133034195434309225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082F03AtanP0 * (q11EdgeS004G003082F03AtanDown ^ 2)) = q11EdgeS004G003082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082F03AtanDown ^ 2) 0 q11EdgeS004G003082F03AtanP0 q11EdgeS004G003082F03AtanP1 q11EdgeS004G003082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a657e54e210c0c03 : q11EdgeS004G003082F03AtanP2 = N3.frac (9772707747487952456128681446522252920100625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G003082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082F03AtanP2_exact : (q11EdgeS004G003082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G003082F03AtanP2 := by
  have hBridge1 : q11EdgeS004G003082F03AtanP2 = N3.frac (9772707747487952456128681446522252920100625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a657e54e210c0c03
  have hBridge2 : q11EdgeS004G003082F03AtanP1 = N3.frac (3126133034195434309225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a5d28df8f20921a3
  have hBridge3 : q11EdgeS004G003082F03AtanDown = N3.frac (55911832685) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (55911832685 : Int) * (55911832685 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3126133034195434309225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G003082F03AtanDown * q11EdgeS004G003082F03AtanDown) = N3.frac (3126133034195434309225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082F03AtanDown ^ 2) = (q11EdgeS004G003082F03AtanDown * q11EdgeS004G003082F03AtanDown) := pow_two q11EdgeS004G003082F03AtanDown
  have hBridge10 : (q11EdgeS004G003082F03AtanDown ^ 2) = N3.frac (3126133034195434309225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3126133034195434309225 : Int) * (3126133034195434309225 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (9772707747487952456128681446522252920100625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082F03AtanP1 * (q11EdgeS004G003082F03AtanDown ^ 2)) = N3.frac (9772707747487952456128681446522252920100625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9772707747487952456128681446522252920100625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (9772707747487952456128681446522252920100625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082F03AtanP1 * (q11EdgeS004G003082F03AtanDown ^ 2)) = q11EdgeS004G003082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082F03AtanDown ^ 2) 1 q11EdgeS004G003082F03AtanP1 q11EdgeS004G003082F03AtanP2 q11EdgeS004G003082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_85f470d75eb8e200 : q11EdgeS004G003082F03AtanP3 = N3.frac (30550784522959741078013420542109270245840676694576854764365765625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G003082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082F03AtanP3_exact : (q11EdgeS004G003082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G003082F03AtanP3 := by
  have hBridge1 : q11EdgeS004G003082F03AtanP3 = N3.frac (30550784522959741078013420542109270245840676694576854764365765625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_85f470d75eb8e200
  have hBridge2 : q11EdgeS004G003082F03AtanP2 = N3.frac (9772707747487952456128681446522252920100625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a657e54e210c0c03
  have hBridge3 : q11EdgeS004G003082F03AtanDown = N3.frac (55911832685) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (55911832685 : Int) * (55911832685 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3126133034195434309225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G003082F03AtanDown * q11EdgeS004G003082F03AtanDown) = N3.frac (3126133034195434309225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082F03AtanDown ^ 2) = (q11EdgeS004G003082F03AtanDown * q11EdgeS004G003082F03AtanDown) := pow_two q11EdgeS004G003082F03AtanDown
  have hBridge10 : (q11EdgeS004G003082F03AtanDown ^ 2) = N3.frac (3126133034195434309225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9772707747487952456128681446522252920100625 : Int) * (3126133034195434309225 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (30550784522959741078013420542109270245840676694576854764365765625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082F03AtanP2 * (q11EdgeS004G003082F03AtanDown ^ 2)) = N3.frac (30550784522959741078013420542109270245840676694576854764365765625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30550784522959741078013420542109270245840676694576854764365765625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (30550784522959741078013420542109270245840676694576854764365765625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082F03AtanP2 * (q11EdgeS004G003082F03AtanDown ^ 2)) = q11EdgeS004G003082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082F03AtanDown ^ 2) 2 q11EdgeS004G003082F03AtanP2 q11EdgeS004G003082F03AtanP3 q11EdgeS004G003082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0d273287ecf11f0a : q11EdgeS004G003082F03AtanP4 = N3.frac (95505816717811049505590983202088387432082390770795352909915289893561129800160125390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G003082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082F03AtanP4_exact : (q11EdgeS004G003082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G003082F03AtanP4 := by
  have hBridge1 : q11EdgeS004G003082F03AtanP4 = N3.frac (95505816717811049505590983202088387432082390770795352909915289893561129800160125390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0d273287ecf11f0a
  have hBridge2 : q11EdgeS004G003082F03AtanP3 = N3.frac (30550784522959741078013420542109270245840676694576854764365765625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_85f470d75eb8e200
  have hBridge3 : q11EdgeS004G003082F03AtanDown = N3.frac (55911832685) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (55911832685 : Int) * (55911832685 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3126133034195434309225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G003082F03AtanDown * q11EdgeS004G003082F03AtanDown) = N3.frac (3126133034195434309225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082F03AtanDown ^ 2) = (q11EdgeS004G003082F03AtanDown * q11EdgeS004G003082F03AtanDown) := pow_two q11EdgeS004G003082F03AtanDown
  have hBridge10 : (q11EdgeS004G003082F03AtanDown ^ 2) = N3.frac (3126133034195434309225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (30550784522959741078013420542109270245840676694576854764365765625 : Int) * (3126133034195434309225 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (95505816717811049505590983202088387432082390770795352909915289893561129800160125390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082F03AtanP3 * (q11EdgeS004G003082F03AtanDown ^ 2)) = N3.frac (95505816717811049505590983202088387432082390770795352909915289893561129800160125390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (95505816717811049505590983202088387432082390770795352909915289893561129800160125390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (95505816717811049505590983202088387432082390770795352909915289893561129800160125390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082F03AtanP3 * (q11EdgeS004G003082F03AtanDown ^ 2)) = q11EdgeS004G003082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082F03AtanDown ^ 2) 3 q11EdgeS004G003082F03AtanP3 q11EdgeS004G003082F03AtanP4 q11EdgeS004G003082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_92d6ab26f39238a6 : q11EdgeS004G003082F03AtanP5 = N3.frac (298563888599363691346852199494785057316711915773463268828951118977737180100256129651019822806356180166015625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G003082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082F03AtanP5_exact : (q11EdgeS004G003082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G003082F03AtanP5 := by
  have hBridge1 : q11EdgeS004G003082F03AtanP5 = N3.frac (298563888599363691346852199494785057316711915773463268828951118977737180100256129651019822806356180166015625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_92d6ab26f39238a6
  have hBridge2 : q11EdgeS004G003082F03AtanP4 = N3.frac (95505816717811049505590983202088387432082390770795352909915289893561129800160125390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0d273287ecf11f0a
  have hBridge3 : q11EdgeS004G003082F03AtanDown = N3.frac (55911832685) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (55911832685 : Int) * (55911832685 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3126133034195434309225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G003082F03AtanDown * q11EdgeS004G003082F03AtanDown) = N3.frac (3126133034195434309225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082F03AtanDown ^ 2) = (q11EdgeS004G003082F03AtanDown * q11EdgeS004G003082F03AtanDown) := pow_two q11EdgeS004G003082F03AtanDown
  have hBridge10 : (q11EdgeS004G003082F03AtanDown ^ 2) = N3.frac (3126133034195434309225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (95505816717811049505590983202088387432082390770795352909915289893561129800160125390625 : Int) * (3126133034195434309225 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (298563888599363691346852199494785057316711915773463268828951118977737180100256129651019822806356180166015625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082F03AtanP4 * (q11EdgeS004G003082F03AtanDown ^ 2)) = N3.frac (298563888599363691346852199494785057316711915773463268828951118977737180100256129651019822806356180166015625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (298563888599363691346852199494785057316711915773463268828951118977737180100256129651019822806356180166015625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (298563888599363691346852199494785057316711915773463268828951118977737180100256129651019822806356180166015625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082F03AtanP4 * (q11EdgeS004G003082F03AtanDown ^ 2)) = q11EdgeS004G003082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082F03AtanDown ^ 2) 4 q11EdgeS004G003082F03AtanP4 q11EdgeS004G003082F03AtanP5 q11EdgeS004G003082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d511c0375a57b948 : q11EdgeS004G003082F03AtanP6 = N3.frac (933350434968316454227521108549123847893791731827392810579319764137065045900122972709532932807695739373979170482711159492431640625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G003082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082F03AtanP6_exact : (q11EdgeS004G003082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G003082F03AtanP6 := by
  have hBridge1 : q11EdgeS004G003082F03AtanP6 = N3.frac (933350434968316454227521108549123847893791731827392810579319764137065045900122972709532932807695739373979170482711159492431640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d511c0375a57b948
  have hBridge2 : q11EdgeS004G003082F03AtanP5 = N3.frac (298563888599363691346852199494785057316711915773463268828951118977737180100256129651019822806356180166015625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_92d6ab26f39238a6
  have hBridge3 : q11EdgeS004G003082F03AtanDown = N3.frac (55911832685) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (55911832685 : Int) * (55911832685 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3126133034195434309225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G003082F03AtanDown * q11EdgeS004G003082F03AtanDown) = N3.frac (3126133034195434309225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082F03AtanDown ^ 2) = (q11EdgeS004G003082F03AtanDown * q11EdgeS004G003082F03AtanDown) := pow_two q11EdgeS004G003082F03AtanDown
  have hBridge10 : (q11EdgeS004G003082F03AtanDown ^ 2) = N3.frac (3126133034195434309225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (298563888599363691346852199494785057316711915773463268828951118977737180100256129651019822806356180166015625 : Int) * (3126133034195434309225 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (933350434968316454227521108549123847893791731827392810579319764137065045900122972709532932807695739373979170482711159492431640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082F03AtanP5 * (q11EdgeS004G003082F03AtanDown ^ 2)) = N3.frac (933350434968316454227521108549123847893791731827392810579319764137065045900122972709532932807695739373979170482711159492431640625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (933350434968316454227521108549123847893791731827392810579319764137065045900122972709532932807695739373979170482711159492431640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (933350434968316454227521108549123847893791731827392810579319764137065045900122972709532932807695739373979170482711159492431640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082F03AtanP5 * (q11EdgeS004G003082F03AtanDown ^ 2)) = q11EdgeS004G003082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082F03AtanDown ^ 2) 5 q11EdgeS004G003082F03AtanP5 q11EdgeS004G003082F03AtanP6 q11EdgeS004G003082F03AtanP5_exact hBridge19
def q11EdgeS004G003082F03AtanSeries : QI := ⟨((382584683035888673726071272591353556327091395508655321212637109693858022830776834435677079391572307183093838481761890533540358354667544284503388766674567615 : Rat) / (9009 * 2 ^ 507)), ((382584683039394087643244479145804115814231477484773781892463606520567567584969871415089546215856998717796653837962654263411332596202491278130717939321585217 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS004G003082F03AtanShifted : QI := ⟨((382584683035888673726071272591353556327091395508655321212637109693858022830776834435677079391572307183093838481761890533540358354667544284503388766674567615 : Rat) / (9009 * 2 ^ 507)), ((382584683039394087643244479145804115814231477484773781892463606520567567584969871415089546215856998717796653837962654263411332596202491278130717939321585217 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS004G003082F03AtanPositive : QI := ⟨((528977088875436127322181271513723172107668239868335668270760409270059816731101393857261045112162987066535245286701940336762175232075588717087540405960449264882291741507471 : Rat) / (859165191650390625 * 2 ^ 507)), ((528977088875770429646099308087689562568215432499341828889324168393871806133376881663383484613185603252321166261789084128247510644044799127076843390364919877012567419306097 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS004G003082F03AtanValue : QI := ⟨((1615668335189 : Rat) / 1099511627776), ((1615668335191 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_25648c9800fb8b22 : q11EdgeS004G003082F03AtanSeries.lo = N3.frac (382584683035888673726071272591353556327091395508655321212637109693858022830776834435677079391572307183093838481761890533540358354667544284503388766674567615) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G003082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c391a22448fcd175 : q11EdgeS004G003082F03AtanSeries.hi = N3.frac (382584683039394087643244479145804115814231477484773781892463606520567567584969871415089546215856998717796653837962654263411332596202491278130717939321585217) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G003082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082F03AtanSeries_exact : atser q11EdgeS004G003082F03AtanRatio = q11EdgeS004G003082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G003082F03AtanRatio q11EdgeS004G003082F03AtanDown q11EdgeS004G003082F03AtanUp q11EdgeS004G003082F03AtanH0 q11EdgeS004G003082F03AtanP6 q11EdgeS004G003082F03AtanSeries
    q11EdgeS004G003082F03AtanDown_exact q11EdgeS004G003082F03AtanUp_exact q11EdgeS004G003082F03AtanH0_exact q11EdgeS004G003082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082F03AtanDown = N3.frac (55911832685) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G003082F03AtanUp = N3.frac (111823665371) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G003082F03AtanH0 = N3.frac (1741569606562499806469605165414753148868615096148403061671174033976840744498218358756668080475868987715317703873117149257) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f85d867d8d6e917f
  have hBridge7 : q11EdgeS004G003082F03AtanP6 = N3.frac (933350434968316454227521108549123847893791731827392810579319764137065045900122972709532932807695739373979170482711159492431640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d511c0375a57b948
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (55911832685 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55911832685 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G003082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (55911832685 : Int) * (1741569606562499806469605165414753148868615096148403061671174033976840744498218358756668080475868987715317703873117149257 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (97374348451403767174673444546681426690118904303514699914100419075229624871275219155398130343646902021119163870572102518661556065045 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G003082F03AtanDown * q11EdgeS004G003082F03AtanH0) = N3.frac (97374348451403767174673444546681426690118904303514699914100419075229624871275219155398130343646902021119163870572102518661556065045) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (55911832685 : Int) * (933350434968316454227521108549123847893791731827392810579319764137065045900122972709532932807695739373979170482711159492431640625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (52185333356420482864901621143504335686781072960169576124882824573545244253329520871060226443641231460265290022704437034723187414425048828125 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G003082F03AtanDown * q11EdgeS004G003082F03AtanP6) = N3.frac (52185333356420482864901621143504335686781072960169576124882824573545244253329520871060226443641231460265290022704437034723187414425048828125) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (52185333356420482864901621143504335686781072960169576124882824573545244253329520871060226443641231460265290022704437034723187414425048828125 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (52185333356420482864901621143504335686781072960169576124882824573545244253329520871060226443641231460265290022704437034723187414425048828125 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G003082F03AtanDown * q11EdgeS004G003082F03AtanP6) / (13 : Rat)) = N3.frac (52185333356420482864901621143504335686781072960169576124882824573545244253329520871060226443641231460265290022704437034723187414425048828125) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((97374348451403767174673444546681426690118904303514699914100419075229624871275219155398130343646902021119163870572102518661556065045 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (52185333356420482864901621143504335686781072960169576124882824573545244253329520871060226443641231460265290022704437034723187414425048828125 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (382584683035888673726071272591353556327091395508655321212637109693858022830776834435677079391572307183093838481761890533540358354667544284503388766674567615 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G003082F03AtanDown * q11EdgeS004G003082F03AtanH0) - ((q11EdgeS004G003082F03AtanDown * q11EdgeS004G003082F03AtanP6) / (13 : Rat))) = N3.frac (382584683035888673726071272591353556327091395508655321212637109693858022830776834435677079391572307183093838481761890533540358354667544284503388766674567615) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((97374348451403767174673444546681426690118904303514699914100419075229624871275219155398130343646902021119163870572102518661556065045 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (52185333356420482864901621143504335686781072960169576124882824573545244253329520871060226443641231460265290022704437034723187414425048828125 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (382584683035961002598103271380604309973996292517917199779759904726367110425635768144212194107499596656944725228565818225511826704397670622259781884350348865 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G003082F03AtanDown * q11EdgeS004G003082F03AtanH0) + ((q11EdgeS004G003082F03AtanDown * q11EdgeS004G003082F03AtanP6) / (13 : Rat))) = N3.frac (382584683035961002598103271380604309973996292517917199779759904726367110425635768144212194107499596656944725228565818225511826704397670622259781884350348865) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((111823665371 : Int) * 549755813888 - (55911832685 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G003082F03AtanUp - q11EdgeS004G003082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((382584683035961002598103271380604309973996292517917199779759904726367110425635768144212194107499596656944725228565818225511826704397670622259781884350348865 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (382584683039394087643244479145804115814231477484773781892463606520567567584969871415089546215856998717796653837962654263411332596202491278130717939321585217 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G003082F03AtanDown * q11EdgeS004G003082F03AtanH0) + ((q11EdgeS004G003082F03AtanDown * q11EdgeS004G003082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G003082F03AtanUp - q11EdgeS004G003082F03AtanDown)) = N3.frac (382584683039394087643244479145804115814231477484773781892463606520567567584969871415089546215856998717796653837962654263411332596202491278130717939321585217) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G003082F03AtanSeries.lo = N3.frac (382584683035888673726071272591353556327091395508655321212637109693858022830776834435677079391572307183093838481761890533540358354667544284503388766674567615) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_25648c9800fb8b22
  have hBridge52 : q11EdgeS004G003082F03AtanSeries.hi = N3.frac (382584683039394087643244479145804115814231477484773781892463606520567567584969871415089546215856998717796653837962654263411332596202491278130717939321585217) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c391a22448fcd175
  have hInt53 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (382584683035888673726071272591353556327091395508655321212637109693858022830776834435677079391572307183093838481761890533540358354667544284503388766674567615 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (382584683035888673726071272591353556327091395508655321212637109693858022830776834435677079391572307183093838481761890533540358354667544284503388766674567615 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G003082F03AtanDown * q11EdgeS004G003082F03AtanH0) - ((q11EdgeS004G003082F03AtanDown * q11EdgeS004G003082F03AtanP6) / (13 : Rat))) = q11EdgeS004G003082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (382584683039394087643244479145804115814231477484773781892463606520567567584969871415089546215856998717796653837962654263411332596202491278130717939321585217 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (382584683039394087643244479145804115814231477484773781892463606520567567584969871415089546215856998717796653837962654263411332596202491278130717939321585217 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G003082F03AtanDown * q11EdgeS004G003082F03AtanH0) + ((q11EdgeS004G003082F03AtanDown * q11EdgeS004G003082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G003082F03AtanUp - q11EdgeS004G003082F03AtanDown)) = q11EdgeS004G003082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_64ec6e3f3153d5d8 : q11EdgeS004G003082F03AtanShifted.lo = N3.frac (382584683035888673726071272591353556327091395508655321212637109693858022830776834435677079391572307183093838481761890533540358354667544284503388766674567615) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G003082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f58d7fb848bc77d1 : q11EdgeS004G003082F03AtanShifted.hi = N3.frac (382584683039394087643244479145804115814231477484773781892463606520567567584969871415089546215856998717796653837962654263411332596202491278130717939321585217) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G003082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082F03AtanShifted_exact : atanS q11EdgeS004G003082F03AtanReduced = q11EdgeS004G003082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G003082F03AtanReduced q11EdgeS004G003082F03AtanRatio q11EdgeS004G003082F03AtanIndex q11EdgeS004G003082F03AtanSeries q11EdgeS004G003082F03AtanShifted
    q11EdgeS004G003082F03AtanIndex_exact q11EdgeS004G003082F03AtanRatio_exact q11EdgeS004G003082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082F03AtanSeries.lo = N3.frac (382584683035888673726071272591353556327091395508655321212637109693858022830776834435677079391572307183093838481761890533540358354667544284503388766674567615) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_25648c9800fb8b22
  have hBridge5 : q11EdgeS004G003082F03AtanSeries.hi = N3.frac (382584683039394087643244479145804115814231477484773781892463606520567567584969871415089546215856998717796653837962654263411332596202491278130717939321585217) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c391a22448fcd175
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (382584683035888673726071272591353556327091395508655321212637109693858022830776834435677079391572307183093838481761890533540358354667544284503388766674567615 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (382584683035888673726071272591353556327091395508655321212637109693858022830776834435677079391572307183093838481761890533540358354667544284503388766674567615 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS004G003082F03AtanSeries.lo) = N3.frac (382584683035888673726071272591353556327091395508655321212637109693858022830776834435677079391572307183093838481761890533540358354667544284503388766674567615) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (382584683039394087643244479145804115814231477484773781892463606520567567584969871415089546215856998717796653837962654263411332596202491278130717939321585217 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (382584683039394087643244479145804115814231477484773781892463606520567567584969871415089546215856998717796653837962654263411332596202491278130717939321585217 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS004G003082F03AtanSeries.hi) = N3.frac (382584683039394087643244479145804115814231477484773781892463606520567567584969871415089546215856998717796653837962654263411332596202491278130717939321585217) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS004G003082F03AtanShifted.lo = N3.frac (382584683035888673726071272591353556327091395508655321212637109693858022830776834435677079391572307183093838481761890533540358354667544284503388766674567615) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_64ec6e3f3153d5d8
  have hBridge17 : q11EdgeS004G003082F03AtanShifted.hi = N3.frac (382584683039394087643244479145804115814231477484773781892463606520567567584969871415089546215856998717796653837962654263411332596202491278130717939321585217) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f58d7fb848bc77d1
  have hInt18 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (382584683035888673726071272591353556327091395508655321212637109693858022830776834435677079391572307183093838481761890533540358354667544284503388766674567615 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (382584683035888673726071272591353556327091395508655321212637109693858022830776834435677079391572307183093838481761890533540358354667544284503388766674567615 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS004G003082F03AtanSeries.lo) = q11EdgeS004G003082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (382584683039394087643244479145804115814231477484773781892463606520567567584969871415089546215856998717796653837962654263411332596202491278130717939321585217 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (382584683039394087643244479145804115814231477484773781892463606520567567584969871415089546215856998717796653837962654263411332596202491278130717939321585217 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS004G003082F03AtanSeries.hi) = q11EdgeS004G003082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS004G003082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_474e60844748b43c : q11EdgeS004G003082F03AtanPositive.lo = N3.frac (528977088875436127322181271513723172107668239868335668270760409270059816731101393857261045112162987066535245286701940336762175232075588717087540405960449264882291741507471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G003082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5feeed81e8f19ce4 : q11EdgeS004G003082F03AtanPositive.hi = N3.frac (528977088875770429646099308087689562568215432499341828889324168393871806133376881663383484613185603252321166261789084128247510644044799127076843390364919877012567419306097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G003082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082F03AtanPositive_exact : atanP q11EdgeS004G003082F03AtanMagnitude = q11EdgeS004G003082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G003082F03AtanMagnitude q11EdgeS004G003082F03AtanReduced q11EdgeS004G003082F03AtanShifted q11EdgeS004G003082F03AtanPositive
    q11EdgeS004G003082F03AtanReduced_exact q11EdgeS004G003082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082F03AtanMagnitude = N3.frac (410457161234387518903) (41744737470000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (41744737470000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41744737469999999999 rfl
  have hInt7 : (1 : Int) * 41744737470000000000 < (410457161234387518903 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 368712423764387518902 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G003082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G003082F03AtanShifted.lo = N3.frac (382584683035888673726071272591353556327091395508655321212637109693858022830776834435677079391572307183093838481761890533540358354667544284503388766674567615) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_64ec6e3f3153d5d8
  have hBridge24 : q11EdgeS004G003082F03AtanShifted.hi = N3.frac (382584683039394087643244479145804115814231477484773781892463606520567567584969871415089546215856998717796653837962654263411332596202491278130717939321585217) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f58d7fb848bc77d1
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (382584683039394087643244479145804115814231477484773781892463606520567567584969871415089546215856998717796653837962654263411332596202491278130717939321585217 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (528977088875436127322181271513723172107668239868335668270760409270059816731101393857261045112162987066535245286701940336762175232075588717087540405960449264882291741507471 : Int) * 100000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G003082F03AtanShifted.hi) = N3.frac (528977088875436127322181271513723172107668239868335668270760409270059816731101393857261045112162987066535245286701940336762175232075588717087540405960449264882291741507471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (382584683035888673726071272591353556327091395508655321212637109693858022830776834435677079391572307183093838481761890533540358354667544284503388766674567615 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (528977088875770429646099308087689562568215432499341828889324168393871806133376881663383484613185603252321166261789084128247510644044799127076843390364919877012567419306097 : Int) * 200000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G003082F03AtanShifted.lo) = N3.frac (528977088875770429646099308087689562568215432499341828889324168393871806133376881663383484613185603252321166261789084128247510644044799127076843390364919877012567419306097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G003082F03AtanPositive.lo = N3.frac (528977088875436127322181271513723172107668239868335668270760409270059816731101393857261045112162987066535245286701940336762175232075588717087540405960449264882291741507471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_474e60844748b43c
  have hBridge46 : q11EdgeS004G003082F03AtanPositive.hi = N3.frac (528977088875770429646099308087689562568215432499341828889324168393871806133376881663383484613185603252321166261789084128247510644044799127076843390364919877012567419306097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5feeed81e8f19ce4
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (528977088875436127322181271513723172107668239868335668270760409270059816731101393857261045112162987066535245286701940336762175232075588717087540405960449264882291741507471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (528977088875436127322181271513723172107668239868335668270760409270059816731101393857261045112162987066535245286701940336762175232075588717087540405960449264882291741507471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G003082F03AtanShifted.hi) = q11EdgeS004G003082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (528977088875770429646099308087689562568215432499341828889324168393871806133376881663383484613185603252321166261789084128247510644044799127076843390364919877012567419306097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (528977088875770429646099308087689562568215432499341828889324168393871806133376881663383484613185603252321166261789084128247510644044799127076843390364919877012567419306097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G003082F03AtanShifted.lo) = q11EdgeS004G003082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G003082F03AtanValue_exact : atanI q11EdgeS004G003082F03AtanArgument = q11EdgeS004G003082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G003082F03AtanArgument q11EdgeS004G003082F03AtanMagnitude q11EdgeS004G003082F03AtanPositive q11EdgeS004G003082F03AtanValue
    q11EdgeS004G003082F03AtanMagnitude_exact q11EdgeS004G003082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082F03AtanArgument = N3.frac (410457161234387518903) (41744737470000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (41744737470000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41744737469999999999 rfl
  have hInt7 : (0 : Int) * 41744737470000000000 ≤ (410457161234387518903 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 410457161234387518903 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G003082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G003082F03AtanPositive.lo = N3.frac (528977088875436127322181271513723172107668239868335668270760409270059816731101393857261045112162987066535245286701940336762175232075588717087540405960449264882291741507471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_474e60844748b43c
  have hBridge10 : q11EdgeS004G003082F03AtanPositive.hi = N3.frac (528977088875770429646099308087689562568215432499341828889324168393871806133376881663383484613185603252321166261789084128247510644044799127076843390364919877012567419306097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5feeed81e8f19ce4
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1615668335189 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (528977088875436127322181271513723172107668239868335668270760409270059816731101393857261045112162987066535245286701940336762175232075588717087540405960449264882291741507471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 99097038941687932404868740499285823783768838996623899343001264660442077027437676704405481453169758216561120522115373153605686094465447527841787358178385742201263275114496 rfl
  have hInt13 : (528977088875436127322181271513723172107668239868335668270760409270059816731101393857261045112162987066535245286701940336762175232075588717087540405960449264882291741507471 : Int) * 1099511627776 < ((1615668335189 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 260888019487710774955346420373759107396891905544415781912552591970149590108911359732891640882817431136128554005535855846907476310586816949910125545296814257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS004G003082F03AtanPositive.lo) = N3.frac (1615668335189) 1099511627776 := root129_rdn_cert (1615668335189 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1615668335191 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (528977088875770429646099308087689562568215432499341828889324168393871806133376881663383484613185603252321166261789084128247510644044799127076843390364919877012567419306097 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 106681272852709236492341779617682969987723884856730055551539397910633285985211194796566298140744974045238059621077611800694615170196038180304099169617727210190240871350271 rfl
  have hInt17 : (528977088875770429646099308087689562568215432499341828889324168393871806133376881663383484613185603252321166261789084128247510644044799127076843390364919877012567419306097 : Int) * 1099511627776 ≤ (1615668335191 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 253303785576689470867873381255361961192936859684309625704014458719958381151137841640730824195242215307451614906573617199818547234856226297447813733857472789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS004G003082F03AtanPositive.hi) = N3.frac (1615668335191) 1099511627776 := root129_rup_cert (1615668335191 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G003082F03AtanValue.lo = N3.frac (1615668335189) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G003082F03AtanValue.hi = N3.frac (1615668335191) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1615668335189 : Int) * 1099511627776 = (1615668335189 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G003082F03AtanPositive.lo) = q11EdgeS004G003082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1615668335191 : Int) * 1099511627776 = (1615668335191 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G003082F03AtanPositive.hi) = q11EdgeS004G003082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G003082F03 : EV := ⟨⟨((5669080807123 : Rat) / 1099511627776), ((5669080807131 : Rat) / 1099511627776)⟩, ⟨((240601590147 : Rat) / 137438953472), ((1924812721177 : Rat) / 1099511627776)⟩, ⟨((1615668335189 : Rat) / 1099511627776), ((1615668335191 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G003082F03AtU_exact : edge q11EdgeS004G003082F03U q11EdgeS004G003082Y = q11EdgeS004G003082F03 := by
  refine q11Edge082_exact q11EdgeS004G003082F03U q11EdgeS004G003082Y q11EdgeS004G003082F03LogArgument q11EdgeS004G003082F03AtanArgument q11EdgeS004G003082F03LogValue q11EdgeS004G003082F03AtanValue q11EdgeS004G003082F03
    q11EdgeS004G003082F03LogArgument_exact q11EdgeS004G003082F03AtanArgument_exact q11EdgeS004G003082F03LogValue_exact q11EdgeS004G003082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082F03U = N3.frac (1231371483703162556709) (214953574453150205000) := rfl
  have hBridge5 : q11EdgeS004G003082Y = N3.frac (25046842482000000) (42990714890630041) := rfl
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
  have hInt17 : 0 < (214953574453150205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 214953574453150204999 rfl
  have hInt18 : (0 : Int) * 214953574453150205000 ≤ (1231371483703162556709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1231371483703162556709 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G003082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (42990714890630041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42990714890630040 rfl
  have hInt22 : (0 : Int) * 42990714890630041 ≤ (25046842482000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25046842482000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G003082F03LogValue.lo = N3.frac (240601590147) (68719476736) := rfl
  have hBridge25 : q11EdgeS004G003082F03LogValue.hi = N3.frac (1924812721177) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (240601590147 : Int) * (137438953472 : Int) = (240601590147 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082F03LogValue.lo) = N3.frac (240601590147) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1924812721177 : Int) * (1099511627776 : Int) = (1924812721177 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082F03LogValue.hi) = N3.frac (1924812721177) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G003082F03AtanValue.lo = N3.frac (1615668335189) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G003082F03AtanValue.hi = N3.frac (1615668335191) (1099511627776) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((240601590147 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (103162636675 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082F03LogValue.lo) - (1 : Rat)) = N3.frac (103162636675) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1181719772716263954752890470400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1231371483703162556709 : Int) * (103162636675 : Int) * (1181719772716263954752890470400 : Int) = (5081261159409001695449386028103 : Int) * 214953574453150205000 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS004G003082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082F03LogValue.lo) - (1 : Rat))) = N3.frac (5081261159409001695449386028103) (1181719772716263954752890470400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (42990714890630041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (369287428973832485860278272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (25046842482000000 : Int) * (1615668335189 : Int) * (369287428973832485860278272 : Int) = (316151486676828599211703125 : Int) * 42990714890630041 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G003082Y * q11EdgeS004G003082F03AtanValue.lo) = N3.frac (316151486676828599211703125) (369287428973832485860278272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1181719772716263954752890470400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (369287428973832485860278272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1181719772716263954752890470400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((5081261159409001695449386028103 : Int) * 369287428973832485860278272 + (316151486676828599211703125 : Int) * 1181719772716263954752890470400) * (1181719772716263954752890470400 : Int) = (6092945916774853212926836028103 : Int) * 1181719772716263954752890470400 * 369287428973832485860278272 := rfl
  have hBridge57 : ((q11EdgeS004G003082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082F03AtanValue.lo)) = N3.frac (6092945916774853212926836028103) (1181719772716263954752890470400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1924812721177 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (825301093401 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082F03LogValue.hi) - (1 : Rat)) = N3.frac (825301093401) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (236343954543252790950578094080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1231371483703162556709 : Int) * (825301093401 : Int) * (236343954543252790950578094080000 : Int) = (1016252231883031710573580368177309 : Int) * 214953574453150205000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G003082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082F03LogValue.hi) - (1 : Rat))) = N3.frac (1016252231883031710573580368177309) (236343954543252790950578094080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (42990714890630041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (369287428973832485860278272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (25046842482000000 : Int) * (1615668335191 : Int) * (369287428973832485860278272 : Int) = (316151486677219956125484375 : Int) * 42990714890630041 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G003082Y * q11EdgeS004G003082F03AtanValue.hi) = N3.frac (316151486677219956125484375) (369287428973832485860278272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (236343954543252790950578094080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (369287428973832485860278272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (236343954543252790950578094080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1016252231883031710573580368177309 : Int) * 369287428973832485860278272 + (316151486677219956125484375 : Int) * 236343954543252790950578094080000) * (236343954543252790950578094080000 : Int) = (1218589183356452482493890368177309 : Int) * 236343954543252790950578094080000 * 369287428973832485860278272 := rfl
  have hBridge77 : ((q11EdgeS004G003082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082F03AtanValue.hi)) = N3.frac (1218589183356452482493890368177309) (236343954543252790950578094080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1181719772716263954752890470400 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5669080807123 : Int) * 1181719772716263954752890470400 ≤ (6092945916774853212926836028103 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 725705569020746500524870729728 rfl
  have hInt80 : (6092945916774853212926836028103 : Int) * 1099511627776 < ((5669080807123 : Int)+1) * 1181719772716263954752890470400 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 456014203695517454228019740671 rfl
  have hBridge81 : (rdn ((q11EdgeS004G003082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082F03AtanValue.lo))) = N3.frac (5669080807123) 1099511627776 := root129_rdn_cert (5669080807123 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (236343954543252790950578094080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5669080807131 : Int)-1) * 236343954543252790950578094080000 < (1218589183356452482493890368177309 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 120033641925121162377493986934783 rfl
  have hInt84 : (1218589183356452482493890368177309 : Int) * 1099511627776 ≤ (5669080807131 : Int) * 236343954543252790950578094080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 116310312618131628573084107145216 rfl
  have hBridge85 : (rup ((q11EdgeS004G003082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082F03AtanValue.hi))) = N3.frac (5669080807131) 1099511627776 := root129_rup_cert (5669080807131 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G003082F03.g.lo = N3.frac (5669080807123) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5669080807123 : Int) * 1099511627776 = (5669080807123 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G003082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082F03AtanValue.lo))) = q11EdgeS004G003082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G003082F03.g.hi = N3.frac (5669080807131) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5669080807131 : Int) * 1099511627776 = (5669080807131 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G003082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082F03AtanValue.hi))) = q11EdgeS004G003082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G003082F03.l.lo = N3.frac (240601590147) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (240601590147 : Int) * 137438953472 = (240601590147 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082F03LogValue.lo) = q11EdgeS004G003082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G003082F03.l.hi = N3.frac (1924812721177) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1924812721177 : Int) * 1099511627776 = (1924812721177 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082F03LogValue.hi) = q11EdgeS004G003082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G003082F03.a.lo = N3.frac (1615668335189) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1615668335189 : Int) * 1099511627776 = (1615668335189 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G003082F03AtanValue.lo = q11EdgeS004G003082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G003082F03.a.hi = N3.frac (1615668335191) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1615668335191 : Int) * 1099511627776 = (1615668335191 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G003082F03AtanValue.hi = q11EdgeS004G003082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G003082F03_exact : edge (q11EdgeS004G003082X + frequencyEdge 3) q11EdgeS004G003082Y = q11EdgeS004G003082F03 := by
  rw [q11EdgeS004G003082F03U_exact]
  exact q11EdgeS004G003082F03AtU_exact

end Li2Lean.P0.Q11Data
end
