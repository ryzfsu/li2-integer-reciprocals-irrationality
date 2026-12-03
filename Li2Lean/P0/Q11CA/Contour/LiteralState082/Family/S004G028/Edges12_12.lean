/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G028.Coordinates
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
def q11EdgeS004G028082F03U : Rat := ((33398936482430670829221 : Rat) / 6154378315848907645000)
def q11EdgeS004G028082F03LogArgument : Rat := ((1145757334788154714569512874444185903747466841 : Rat) / 37876372454591236829372080539739446025000000)
def q11EdgeS004G028082F03AtanArgument : Rat := ((33398936482430670829221 : Rat) / 5501670349150000000000)
theorem q11EdgeS004G028082F03U_exact : q11EdgeS004G028082X + frequencyEdge 3 = q11EdgeS004G028082F03U := by
  have hBridge1 : q11EdgeS004G028082X = N3.frac (11858612376959494071721) (6154378315848907645000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11858612376959494071721 : Int) * 2 + (7 : Int) * 6154378315848907645000) * (6154378315848907645000 : Int) = (33398936482430670829221 : Int) * 6154378315848907645000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G028082X + frequencyEdge 3) = N3.frac (33398936482430670829221) (6154378315848907645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G028082F03U = N3.frac (33398936482430670829221) (6154378315848907645000) := rfl
  have hInt9 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (33398936482430670829221 : Int) * 6154378315848907645000 = (33398936482430670829221 : Int) * 6154378315848907645000 := rfl
  have hBridge12 : (q11EdgeS004G028082X + frequencyEdge 3) = q11EdgeS004G028082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G028082F03LogArgument_exact : q11EdgeS004G028082F03U ^ 2 + q11EdgeS004G028082Y ^ 2 = q11EdgeS004G028082F03LogArgument := by
  have hBridge1 : q11EdgeS004G028082F03U = N3.frac (33398936482430670829221) (6154378315848907645000) := rfl
  have hInt2 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (33398936482430670829221 : Int) * (33398936482430670829221 : Int) * (37876372454591236829372080539739446025000000 : Int) = (1115488958157438431663790374444185903747466841 : Int) * 6154378315848907645000 * 6154378315848907645000 := rfl
  have hBridge6 : (q11EdgeS004G028082F03U * q11EdgeS004G028082F03U) = N3.frac (1115488958157438431663790374444185903747466841) (37876372454591236829372080539739446025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082F03U ^ 2) = (q11EdgeS004G028082F03U * q11EdgeS004G028082F03U) := pow_two q11EdgeS004G028082F03U
  have hBridge8 : (q11EdgeS004G028082F03U ^ 2) = N3.frac (1115488958157438431663790374444185903747466841) (37876372454591236829372080539739446025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082Y = N3.frac (1100334069830000000) (1230875663169781529) := rfl
  have hInt10 : (1230875663169781529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1230875663169781529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1515054898183649473174883221589577841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1100334069830000000 : Int) * (1100334069830000000 : Int) * (1515054898183649473174883221589577841 : Int) = (1210735065228651316228900000000000000 : Int) * 1230875663169781529 * 1230875663169781529 := rfl
  have hBridge14 : (q11EdgeS004G028082Y * q11EdgeS004G028082Y) = N3.frac (1210735065228651316228900000000000000) (1515054898183649473174883221589577841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G028082Y ^ 2) = (q11EdgeS004G028082Y * q11EdgeS004G028082Y) := pow_two q11EdgeS004G028082Y
  have hBridge16 : (q11EdgeS004G028082Y ^ 2) = N3.frac (1210735065228651316228900000000000000) (1515054898183649473174883221589577841) := hBridge15.trans hBridge14
  have hInt17 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1515054898183649473174883221589577841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1115488958157438431663790374444185903747466841 : Int) * 1515054898183649473174883221589577841 + (1210735065228651316228900000000000000 : Int) * 37876372454591236829372080539739446025000000) * (37876372454591236829372080539739446025000000 : Int) = (1145757334788154714569512874444185903747466841 : Int) * 37876372454591236829372080539739446025000000 * 1515054898183649473174883221589577841 := rfl
  have hBridge21 : ((q11EdgeS004G028082F03U ^ 2) + (q11EdgeS004G028082Y ^ 2)) = N3.frac (1145757334788154714569512874444185903747466841) (37876372454591236829372080539739446025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G028082F03LogArgument = N3.frac (1145757334788154714569512874444185903747466841) (37876372454591236829372080539739446025000000) := rfl
  have hInt23 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1145757334788154714569512874444185903747466841 : Int) * 37876372454591236829372080539739446025000000 = (1145757334788154714569512874444185903747466841 : Int) * 37876372454591236829372080539739446025000000 := rfl
  have hBridge26 : ((q11EdgeS004G028082F03U ^ 2) + (q11EdgeS004G028082Y ^ 2)) = q11EdgeS004G028082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G028082F03AtanArgument_exact : q11EdgeS004G028082F03U / q11EdgeS004G028082Y = q11EdgeS004G028082F03AtanArgument := by
  have hBridge1 : q11EdgeS004G028082F03U = N3.frac (33398936482430670829221) (6154378315848907645000) := rfl
  have hBridge2 : q11EdgeS004G028082Y = N3.frac (1100334069830000000) (1230875663169781529) := rfl
  have hInt3 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1230875663169781529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100334069830000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (33398936482430670829221 : Int) * 1230875663169781529 * (5501670349150000000000 : Int) = (33398936482430670829221 : Int) * 6154378315848907645000 * (1100334069830000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G028082F03U / q11EdgeS004G028082Y) = N3.frac (33398936482430670829221) (5501670349150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G028082F03AtanArgument = N3.frac (33398936482430670829221) (5501670349150000000000) := rfl
  have hInt10 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (33398936482430670829221 : Int) * 5501670349150000000000 = (33398936482430670829221 : Int) * 5501670349150000000000 := rfl
  have hBridge13 : (q11EdgeS004G028082F03U / q11EdgeS004G028082Y) = q11EdgeS004G028082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G028082F03LogK : Int := 5
def q11EdgeS004G028082F03LogDown : Rat := ((1039379425887 : Rat) / 1099511627776)
def q11EdgeS004G028082F03LogUp : Rat := ((32480607059 : Rat) / 34359738368)
def q11EdgeS004G028082F03LogY : Rat := ((-60132201889 : Rat) / 2138891053663)
theorem q11EdgeS004G028082F03LogK_exact : logRed q11EdgeS004G028082F03LogArgument = q11EdgeS004G028082F03LogK := by
  have hBridge1 : q11EdgeS004G028082F03LogArgument = N3.frac (1145757334788154714569512874444185903747466841) (37876372454591236829372080539739446025000000) := rfl
  have hInt2 : (37876372454591236829372080539739446025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (15038956849789698195008107946923062021574761 : Int) * 1145757334788154714569512874444185903747466841 + (-454927280559055462629381267932886808012244618 : Int) * 37876372454591236829372080539739446025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G028082F03LogArgument.num = (1145757334788154714569512874444185903747466841 : Int) ∧ q11EdgeS004G028082F03LogArgument.den = (37876372454591236829372080539739446025000000 : Nat) := N3.canonical hInt2 (15038956849789698195008107946923062021574761) (-454927280559055462629381267932886808012244618) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1145757334788154714569512874444185903747466841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1145757334788154714569512874444185903747466841 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1145757334788154714569512874444185903747466841 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 37876372454591236829372080539739446025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (37876372454591236829372080539739446025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 37876372454591236829372080539739446025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1212043918546919578539906577271662272800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1145757334788154714569512874444185903747466841 : Int) * 1 * (1212043918546919578539906577271662272800000000 : Int) = (1145757334788154714569512874444185903747466841 : Int) * 37876372454591236829372080539739446025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS004G028082F03LogArgument / pow2z (5 : Int)) = N3.frac (1145757334788154714569512874444185903747466841) (1212043918546919578539906577271662272800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1212043918546919578539906577271662272800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1212043918546919578539906577271662272799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1145757334788154714569512874444185903747466841 : Int) * 3 ≤ (4 : Int) * 1212043918546919578539906577271662272800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1410903669823214170451087685754091379957599477 rfl
  have hBridge42 : (q11EdgeS004G028082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1212043918546919578539906577271662272800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1212043918546919578539906577271662272799999999 rfl
  have hInt45 : (2 : Int) * 1212043918546919578539906577271662272800000000 ≤ (1145757334788154714569512874444185903747466841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1013184167270624986628725468789233165642400523 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G028082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS004G028082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G028082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1145757334788154714569512874444185903747466841 : Int) - (Nat.log2 37876372454591236829372080539739446025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G028082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS004G028082F03LogDown_exact : rdn (q11EdgeS004G028082F03LogArgument / pow2z q11EdgeS004G028082F03LogK) = q11EdgeS004G028082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G028082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G028082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G028082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082F03LogArgument = N3.frac (1145757334788154714569512874444185903747466841) (37876372454591236829372080539739446025000000) := rfl
  have hInt10 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1212043918546919578539906577271662272800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1145757334788154714569512874444185903747466841 : Int) * 1 * (1212043918546919578539906577271662272800000000 : Int) = (1145757334788154714569512874444185903747466841 : Int) * 37876372454591236829372080539739446025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082F03LogArgument / pow2z q11EdgeS004G028082F03LogK) = N3.frac (1145757334788154714569512874444185903747466841) (1212043918546919578539906577271662272800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1212043918546919578539906577271662272800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1039379425887 : Int) * 1212043918546919578539906577271662272800000000 ≤ (1145757334788154714569512874444185903747466841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88319524485659680280018351509348810894575616 rfl
  have hInt18 : (1145757334788154714569512874444185903747466841 : Int) * 1099511627776 < ((1039379425887 : Int)+1) * 1212043918546919578539906577271662272800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1123724394061259898259888225762313461905424383 rfl
  have hBridge19 : (rdn (q11EdgeS004G028082F03LogArgument / pow2z q11EdgeS004G028082F03LogK)) = N3.frac (1039379425887) 1099511627776 := root129_rdn_cert (1039379425887 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G028082F03LogDown = N3.frac (1039379425887) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1039379425887 : Int) * 1099511627776 = (1039379425887 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G028082F03LogArgument / pow2z q11EdgeS004G028082F03LogK)) = q11EdgeS004G028082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G028082F03LogUp_exact : rup (q11EdgeS004G028082F03LogArgument / pow2z q11EdgeS004G028082F03LogK) = q11EdgeS004G028082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G028082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G028082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G028082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082F03LogArgument = N3.frac (1145757334788154714569512874444185903747466841) (37876372454591236829372080539739446025000000) := rfl
  have hInt10 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1212043918546919578539906577271662272800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1145757334788154714569512874444185903747466841 : Int) * 1 * (1212043918546919578539906577271662272800000000 : Int) = (1145757334788154714569512874444185903747466841 : Int) * 37876372454591236829372080539739446025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082F03LogArgument / pow2z q11EdgeS004G028082F03LogK) = N3.frac (1145757334788154714569512874444185903747466841) (1212043918546919578539906577271662272800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1212043918546919578539906577271662272800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1039379425888 : Int)-1) * 1212043918546919578539906577271662272800000000 < (1145757334788154714569512874444185903747466841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88319524485659680280018351509348810894575615 rfl
  have hInt18 : (1145757334788154714569512874444185903747466841 : Int) * 1099511627776 ≤ (1039379425888 : Int) * 1212043918546919578539906577271662272800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1123724394061259898259888225762313461905424384 rfl
  have hBridge19 : (rup (q11EdgeS004G028082F03LogArgument / pow2z q11EdgeS004G028082F03LogK)) = N3.frac (1039379425888) 1099511627776 := root129_rup_cert (1039379425888 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G028082F03LogUp = N3.frac (32480607059) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1039379425888 : Int) * 34359738368 = (32480607059 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G028082F03LogArgument / pow2z q11EdgeS004G028082F03LogK)) = q11EdgeS004G028082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G028082F03LogY_exact : logCoordinate q11EdgeS004G028082F03LogDown = q11EdgeS004G028082F03LogY := by
  have hBridge1 : q11EdgeS004G028082F03LogDown = N3.frac (1039379425887) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1039379425887 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-60132201889 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G028082F03LogDown - (1 : Rat)) = N3.frac (-60132201889) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1039379425887 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2138891053663 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G028082F03LogDown + (1 : Rat)) = N3.frac (2138891053663) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2138891053663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2138891053663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-60132201889 : Int) * 1099511627776 * (2138891053663 : Int) = (-60132201889 : Int) * 1099511627776 * (2138891053663 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G028082F03LogDown - (1 : Rat)) / (q11EdgeS004G028082F03LogDown + (1 : Rat))) = N3.frac (-60132201889) (2138891053663) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G028082F03LogDown = ((q11EdgeS004G028082F03LogDown - (1 : Rat)) / (q11EdgeS004G028082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G028082F03LogDown = N3.frac (-60132201889) (2138891053663) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G028082F03LogY = N3.frac (-60132201889) (2138891053663) := rfl
  have hInt23 : (2138891053663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2138891053663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-60132201889 : Int) * 2138891053663 = (-60132201889 : Int) * 2138891053663 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G028082F03LogDown = q11EdgeS004G028082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G028082F03LogH0 : Rat := ((992216162636218544366798847908069603347575922344650086634521199717820630498477772151240231657710847933957906585017273095431476 : Rat) / 991954697678219518346931337005764871657831619090378055993134873475697838551133940949077146986656017993447192874024255818830255)
def q11EdgeS004G028082F03LogH1 : Rat := ((72310152654711741000113282574865875355456983274968118279689399804477661395040932669615816069589464901 : Rat) / 216827573947016932722550285423533945543507497897113396211841236305740963787379987209576960857493574895)
def q11EdgeS004G028082F03LogH2 : Rat := ((9484456400949477586709358344620703014214761369198259452859698790318754790816 : Rat) / 47395508014419470513140878928832782944841842935005941553211894162295304849455)
def q11EdgeS004G028082F03LogH3 : Rat := ((296182148859075214557069753192810222468951763408985 : Rat) / 2072000473974592330113977112366465367774230011706339)
def q11EdgeS004G028082F03LogH4 : Rat := ((50355947269171976899408148 : Rat) / 452910639004522216226039331)
def q11EdgeS004G028082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G028082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G028082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G028082F03LogP1 : Rat := ((3615881704019455168321 : Rat) / 4574854939439618345717569)
def q11EdgeS004G028082F03LogP2 : Rat := ((13074600497462638790360667101542398441959041 : Rat) / 20929297716915074041555324367338034017921515269761)
def q11EdgeS004G028082F03LogP3 : Rat := ((47276208726138822579033793704777159317316156829692225291642740161 : Rat) / 95748501039231253561900765512793500898670389767688770814569483156152131009)
def q11EdgeS004G028082F03LogP4 : Rat := ((170945178168250281725976148440501965554650251680393380664191544226259877168429921639681 : Rat) / 438035502923266530752626839239462516249510096761845244872406537991395886439151489312276688600997121)
def q11EdgeS004G028082F03LogP5 : Rat := ((618117542128922194600729340375433726191039304563726745437084639035555999472919881681676797289216834167745601 : Rat) / 2003948884198423269387740074759120952844104280990662739380070451466056239497240284745610397952840440390802409846513648118849)
def q11EdgeS004G028082F03LogP6 : Rat := ((2235039911517444553520585796897789208305091994593290136753633916691639144329524912704186926938860373788735295609384338616562305921 : Rat) / 9167775451259668443344909273243099568364308851570153076164106281803068947206844835010969003411296780848239504961722665636948135082284712651899358081)
theorem q11EdgeS004G028082F03LogH6_exact : hsum (q11EdgeS004G028082F03LogY ^ 2) 6 0 = q11EdgeS004G028082F03LogH6 := by
  have hBridge1 : q11EdgeS004G028082F03LogY = N3.frac (-60132201889) (2138891053663) := rfl
  have hInt2 : (2138891053663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2138891053663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4574854939439618345717569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-60132201889 : Int) * (-60132201889 : Int) * (4574854939439618345717569 : Int) = (3615881704019455168321 : Int) * 2138891053663 * 2138891053663 := rfl
  have hBridge6 : (q11EdgeS004G028082F03LogY * q11EdgeS004G028082F03LogY) = N3.frac (3615881704019455168321) (4574854939439618345717569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082F03LogY ^ 2) = (q11EdgeS004G028082F03LogY * q11EdgeS004G028082F03LogY) := pow_two q11EdgeS004G028082F03LogY
  have hBridge8 : (q11EdgeS004G028082F03LogY ^ 2) = N3.frac (3615881704019455168321) (4574854939439618345717569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G028082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G028082F03LogH5_exact : hsum (q11EdgeS004G028082F03LogY ^ 2) 5 1 = q11EdgeS004G028082F03LogH5 := by
  have hBridge1 : q11EdgeS004G028082F03LogY = N3.frac (-60132201889) (2138891053663) := rfl
  have hInt2 : (2138891053663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2138891053663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4574854939439618345717569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-60132201889 : Int) * (-60132201889 : Int) * (4574854939439618345717569 : Int) = (3615881704019455168321 : Int) * 2138891053663 * 2138891053663 := rfl
  have hBridge6 : (q11EdgeS004G028082F03LogY * q11EdgeS004G028082F03LogY) = N3.frac (3615881704019455168321) (4574854939439618345717569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082F03LogY ^ 2) = (q11EdgeS004G028082F03LogY * q11EdgeS004G028082F03LogY) := pow_two q11EdgeS004G028082F03LogY
  have hBridge8 : (q11EdgeS004G028082F03LogY ^ 2) = N3.frac (3615881704019455168321) (4574854939439618345717569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4574854939439618345717569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3615881704019455168321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4574854939439618345717569 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G028082F03LogY ^ 2) * q11EdgeS004G028082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G028082F03LogY ^ 2) * q11EdgeS004G028082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G028082F03LogY ^ 2) * q11EdgeS004G028082F03LogH6)) = q11EdgeS004G028082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082F03LogY ^ 2) 5 0 q11EdgeS004G028082F03LogH6 q11EdgeS004G028082F03LogH5 q11EdgeS004G028082F03LogH6_exact hBridge32
theorem q11EdgeS004G028082F03LogH4_exact : hsum (q11EdgeS004G028082F03LogY ^ 2) 4 2 = q11EdgeS004G028082F03LogH4 := by
  have hBridge1 : q11EdgeS004G028082F03LogY = N3.frac (-60132201889) (2138891053663) := rfl
  have hInt2 : (2138891053663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2138891053663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4574854939439618345717569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-60132201889 : Int) * (-60132201889 : Int) * (4574854939439618345717569 : Int) = (3615881704019455168321 : Int) * 2138891053663 * 2138891053663 := rfl
  have hBridge6 : (q11EdgeS004G028082F03LogY * q11EdgeS004G028082F03LogY) = N3.frac (3615881704019455168321) (4574854939439618345717569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082F03LogY ^ 2) = (q11EdgeS004G028082F03LogY * q11EdgeS004G028082F03LogY) := pow_two q11EdgeS004G028082F03LogY
  have hBridge8 : (q11EdgeS004G028082F03LogY ^ 2) = N3.frac (3615881704019455168321) (4574854939439618345717569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082F03LogH4 = N3.frac (50355947269171976899408148) (452910639004522216226039331) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4574854939439618345717569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50323404333835801802893259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3615881704019455168321 : Int) * (1 : Int) * (50323404333835801802893259 : Int) = (3615881704019455168321 : Int) * 4574854939439618345717569 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G028082F03LogY ^ 2) * q11EdgeS004G028082F03LogH5) = N3.frac (3615881704019455168321) (50323404333835801802893259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50323404333835801802893259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (452910639004522216226039331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50323404333835801802893259 + (3615881704019455168321 : Int) * 9) * (452910639004522216226039331 : Int) = (50355947269171976899408148 : Int) * 9 * 50323404333835801802893259 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G028082F03LogY ^ 2) * q11EdgeS004G028082F03LogH5)) = N3.frac (50355947269171976899408148) (452910639004522216226039331) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (452910639004522216226039331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (452910639004522216226039331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50355947269171976899408148 : Int) * 452910639004522216226039331 = (50355947269171976899408148 : Int) * 452910639004522216226039331 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G028082F03LogY ^ 2) * q11EdgeS004G028082F03LogH5)) = q11EdgeS004G028082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082F03LogY ^ 2) 4 1 q11EdgeS004G028082F03LogH5 q11EdgeS004G028082F03LogH4 q11EdgeS004G028082F03LogH5_exact hBridge32
theorem q11EdgeS004G028082F03LogH3_exact : hsum (q11EdgeS004G028082F03LogY ^ 2) 3 3 = q11EdgeS004G028082F03LogH3 := by
  have hBridge1 : q11EdgeS004G028082F03LogY = N3.frac (-60132201889) (2138891053663) := rfl
  have hInt2 : (2138891053663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2138891053663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4574854939439618345717569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-60132201889 : Int) * (-60132201889 : Int) * (4574854939439618345717569 : Int) = (3615881704019455168321 : Int) * 2138891053663 * 2138891053663 := rfl
  have hBridge6 : (q11EdgeS004G028082F03LogY * q11EdgeS004G028082F03LogY) = N3.frac (3615881704019455168321) (4574854939439618345717569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082F03LogY ^ 2) = (q11EdgeS004G028082F03LogY * q11EdgeS004G028082F03LogY) := pow_two q11EdgeS004G028082F03LogY
  have hBridge8 : (q11EdgeS004G028082F03LogY ^ 2) = N3.frac (3615881704019455168321) (4574854939439618345717569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082F03LogH3 = N3.frac (296182148859075214557069753192810222468951763408985) (2072000473974592330113977112366465367774230011706339) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082F03LogH4 = N3.frac (50355947269171976899408148) (452910639004522216226039331) := rfl
  have hInt19 : (4574854939439618345717569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (452910639004522216226039331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2072000473974592330113977112366465367774230011706339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3615881704019455168321 : Int) * (50355947269171976899408148 : Int) * (2072000473974592330113977112366465367774230011706339 : Int) = (182081148419167397930165711886598501204618879508 : Int) * 4574854939439618345717569 * 452910639004522216226039331 := rfl
  have hBridge23 : ((q11EdgeS004G028082F03LogY ^ 2) * q11EdgeS004G028082F03LogH4) = N3.frac (182081148419167397930165711886598501204618879508) (2072000473974592330113977112366465367774230011706339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2072000473974592330113977112366465367774230011706339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2072000473974592330113977112366465367774230011706339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2072000473974592330113977112366465367774230011706339 + (182081148419167397930165711886598501204618879508 : Int) * 7) * (2072000473974592330113977112366465367774230011706339 : Int) = (296182148859075214557069753192810222468951763408985 : Int) * 7 * 2072000473974592330113977112366465367774230011706339 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G028082F03LogY ^ 2) * q11EdgeS004G028082F03LogH4)) = N3.frac (296182148859075214557069753192810222468951763408985) (2072000473974592330113977112366465367774230011706339) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2072000473974592330113977112366465367774230011706339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2072000473974592330113977112366465367774230011706339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (296182148859075214557069753192810222468951763408985 : Int) * 2072000473974592330113977112366465367774230011706339 = (296182148859075214557069753192810222468951763408985 : Int) * 2072000473974592330113977112366465367774230011706339 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G028082F03LogY ^ 2) * q11EdgeS004G028082F03LogH4)) = q11EdgeS004G028082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082F03LogY ^ 2) 3 2 q11EdgeS004G028082F03LogH4 q11EdgeS004G028082F03LogH3 q11EdgeS004G028082F03LogH4_exact hBridge32
theorem q11EdgeS004G028082F03LogH2_exact : hsum (q11EdgeS004G028082F03LogY ^ 2) 2 4 = q11EdgeS004G028082F03LogH2 := by
  have hBridge1 : q11EdgeS004G028082F03LogY = N3.frac (-60132201889) (2138891053663) := rfl
  have hInt2 : (2138891053663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2138891053663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4574854939439618345717569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-60132201889 : Int) * (-60132201889 : Int) * (4574854939439618345717569 : Int) = (3615881704019455168321 : Int) * 2138891053663 * 2138891053663 := rfl
  have hBridge6 : (q11EdgeS004G028082F03LogY * q11EdgeS004G028082F03LogY) = N3.frac (3615881704019455168321) (4574854939439618345717569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082F03LogY ^ 2) = (q11EdgeS004G028082F03LogY * q11EdgeS004G028082F03LogY) := pow_two q11EdgeS004G028082F03LogY
  have hBridge8 : (q11EdgeS004G028082F03LogY ^ 2) = N3.frac (3615881704019455168321) (4574854939439618345717569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082F03LogH2 = N3.frac (9484456400949477586709358344620703014214761369198259452859698790318754790816) (47395508014419470513140878928832782944841842935005941553211894162295304849455) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082F03LogH3 = N3.frac (296182148859075214557069753192810222468951763408985) (2072000473974592330113977112366465367774230011706339) := rfl
  have hInt19 : (4574854939439618345717569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2072000473974592330113977112366465367774230011706339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9479101602883894102628175785766556588968368587001188310642378832459060969891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3615881704019455168321 : Int) * (296182148859075214557069753192810222468951763408985 : Int) * (9479101602883894102628175785766556588968368587001188310642378832459060969891 : Int) = (1070959613116696816236511770829285049278556439414228443463991571938764185 : Int) * 4574854939439618345717569 * 2072000473974592330113977112366465367774230011706339 := rfl
  have hBridge23 : ((q11EdgeS004G028082F03LogY ^ 2) * q11EdgeS004G028082F03LogH3) = N3.frac (1070959613116696816236511770829285049278556439414228443463991571938764185) (9479101602883894102628175785766556588968368587001188310642378832459060969891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9479101602883894102628175785766556588968368587001188310642378832459060969891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (47395508014419470513140878928832782944841842935005941553211894162295304849455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9479101602883894102628175785766556588968368587001188310642378832459060969891 + (1070959613116696816236511770829285049278556439414228443463991571938764185 : Int) * 5) * (47395508014419470513140878928832782944841842935005941553211894162295304849455 : Int) = (9484456400949477586709358344620703014214761369198259452859698790318754790816 : Int) * 5 * 9479101602883894102628175785766556588968368587001188310642378832459060969891 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G028082F03LogY ^ 2) * q11EdgeS004G028082F03LogH3)) = N3.frac (9484456400949477586709358344620703014214761369198259452859698790318754790816) (47395508014419470513140878928832782944841842935005941553211894162295304849455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (47395508014419470513140878928832782944841842935005941553211894162295304849455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (47395508014419470513140878928832782944841842935005941553211894162295304849455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9484456400949477586709358344620703014214761369198259452859698790318754790816 : Int) * 47395508014419470513140878928832782944841842935005941553211894162295304849455 = (9484456400949477586709358344620703014214761369198259452859698790318754790816 : Int) * 47395508014419470513140878928832782944841842935005941553211894162295304849455 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G028082F03LogY ^ 2) * q11EdgeS004G028082F03LogH3)) = q11EdgeS004G028082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082F03LogY ^ 2) 2 3 q11EdgeS004G028082F03LogH3 q11EdgeS004G028082F03LogH2 q11EdgeS004G028082F03LogH3_exact hBridge32
theorem q11EdgeS004G028082F03LogH1_exact : hsum (q11EdgeS004G028082F03LogY ^ 2) 1 5 = q11EdgeS004G028082F03LogH1 := by
  have hBridge1 : q11EdgeS004G028082F03LogY = N3.frac (-60132201889) (2138891053663) := rfl
  have hInt2 : (2138891053663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2138891053663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4574854939439618345717569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-60132201889 : Int) * (-60132201889 : Int) * (4574854939439618345717569 : Int) = (3615881704019455168321 : Int) * 2138891053663 * 2138891053663 := rfl
  have hBridge6 : (q11EdgeS004G028082F03LogY * q11EdgeS004G028082F03LogY) = N3.frac (3615881704019455168321) (4574854939439618345717569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082F03LogY ^ 2) = (q11EdgeS004G028082F03LogY * q11EdgeS004G028082F03LogY) := pow_two q11EdgeS004G028082F03LogY
  have hBridge8 : (q11EdgeS004G028082F03LogY ^ 2) = N3.frac (3615881704019455168321) (4574854939439618345717569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082F03LogH1 = N3.frac (72310152654711741000113282574865875355456983274968118279689399804477661395040932669615816069589464901) (216827573947016932722550285423533945543507497897113396211841236305740963787379987209576960857493574895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082F03LogH2 = N3.frac (9484456400949477586709358344620703014214761369198259452859698790318754790816) (47395508014419470513140878928832782944841842935005941553211894162295304849455) := rfl
  have hInt19 : (4574854939439618345717569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (47395508014419470513140878928832782944841842935005941553211894162295304849455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (216827573947016932722550285423533945543507497897113396211841236305740963787379987209576960857493574895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3615881704019455168321 : Int) * (9484456400949477586709358344620703014214761369198259452859698790318754790816 : Int) * (216827573947016932722550285423533945543507497897113396211841236305740963787379987209576960857493574895 : Int) = (34294672372763425929854100354560174287817309263652875742321035897340132580936933090162450424939936 : Int) * 4574854939439618345717569 * 47395508014419470513140878928832782944841842935005941553211894162295304849455 := rfl
  have hBridge23 : ((q11EdgeS004G028082F03LogY ^ 2) * q11EdgeS004G028082F03LogH2) = N3.frac (34294672372763425929854100354560174287817309263652875742321035897340132580936933090162450424939936) (216827573947016932722550285423533945543507497897113396211841236305740963787379987209576960857493574895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (216827573947016932722550285423533945543507497897113396211841236305740963787379987209576960857493574895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (216827573947016932722550285423533945543507497897113396211841236305740963787379987209576960857493574895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 216827573947016932722550285423533945543507497897113396211841236305740963787379987209576960857493574895 + (34294672372763425929854100354560174287817309263652875742321035897340132580936933090162450424939936 : Int) * 3) * (216827573947016932722550285423533945543507497897113396211841236305740963787379987209576960857493574895 : Int) = (72310152654711741000113282574865875355456983274968118279689399804477661395040932669615816069589464901 : Int) * 3 * 216827573947016932722550285423533945543507497897113396211841236305740963787379987209576960857493574895 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G028082F03LogY ^ 2) * q11EdgeS004G028082F03LogH2)) = N3.frac (72310152654711741000113282574865875355456983274968118279689399804477661395040932669615816069589464901) (216827573947016932722550285423533945543507497897113396211841236305740963787379987209576960857493574895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (216827573947016932722550285423533945543507497897113396211841236305740963787379987209576960857493574895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (216827573947016932722550285423533945543507497897113396211841236305740963787379987209576960857493574895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (72310152654711741000113282574865875355456983274968118279689399804477661395040932669615816069589464901 : Int) * 216827573947016932722550285423533945543507497897113396211841236305740963787379987209576960857493574895 = (72310152654711741000113282574865875355456983274968118279689399804477661395040932669615816069589464901 : Int) * 216827573947016932722550285423533945543507497897113396211841236305740963787379987209576960857493574895 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G028082F03LogY ^ 2) * q11EdgeS004G028082F03LogH2)) = q11EdgeS004G028082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082F03LogY ^ 2) 1 4 q11EdgeS004G028082F03LogH2 q11EdgeS004G028082F03LogH1 q11EdgeS004G028082F03LogH2_exact hBridge32
theorem q11EdgeS004G028082F03LogH0_exact : hsum (q11EdgeS004G028082F03LogY ^ 2) 0 6 = q11EdgeS004G028082F03LogH0 := by
  have hBridge1 : q11EdgeS004G028082F03LogY = N3.frac (-60132201889) (2138891053663) := rfl
  have hInt2 : (2138891053663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2138891053663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4574854939439618345717569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-60132201889 : Int) * (-60132201889 : Int) * (4574854939439618345717569 : Int) = (3615881704019455168321 : Int) * 2138891053663 * 2138891053663 := rfl
  have hBridge6 : (q11EdgeS004G028082F03LogY * q11EdgeS004G028082F03LogY) = N3.frac (3615881704019455168321) (4574854939439618345717569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082F03LogY ^ 2) = (q11EdgeS004G028082F03LogY * q11EdgeS004G028082F03LogY) := pow_two q11EdgeS004G028082F03LogY
  have hBridge8 : (q11EdgeS004G028082F03LogY ^ 2) = N3.frac (3615881704019455168321) (4574854939439618345717569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082F03LogH0 = N3.frac (992216162636218544366798847908069603347575922344650086634521199717820630498477772151240231657710847933957906585017273095431476) (991954697678219518346931337005764871657831619090378055993134873475697838551133940949077146986656017993447192874024255818830255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082F03LogH1 = N3.frac (72310152654711741000113282574865875355456983274968118279689399804477661395040932669615816069589464901) (216827573947016932722550285423533945543507497897113396211841236305740963787379987209576960857493574895) := rfl
  have hInt19 : (4574854939439618345717569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (216827573947016932722550285423533945543507497897113396211841236305740963787379987209576960857493574895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (991954697678219518346931337005764871657831619090378055993134873475697838551133940949077146986656017993447192874024255818830255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3615881704019455168321 : Int) * (72310152654711741000113282574865875355456983274968118279689399804477661395040932669615816069589464901 : Int) * (991954697678219518346931337005764871657831619090378055993134873475697838551133940949077146986656017993447192874024255818830255 : Int) = (261464957999026019867510902304731689744303254272030641386326242122791947343831202163084671054829940510713710993017276601221 : Int) * 4574854939439618345717569 * 216827573947016932722550285423533945543507497897113396211841236305740963787379987209576960857493574895 := rfl
  have hBridge23 : ((q11EdgeS004G028082F03LogY ^ 2) * q11EdgeS004G028082F03LogH1) = N3.frac (261464957999026019867510902304731689744303254272030641386326242122791947343831202163084671054829940510713710993017276601221) (991954697678219518346931337005764871657831619090378055993134873475697838551133940949077146986656017993447192874024255818830255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (991954697678219518346931337005764871657831619090378055993134873475697838551133940949077146986656017993447192874024255818830255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (991954697678219518346931337005764871657831619090378055993134873475697838551133940949077146986656017993447192874024255818830255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 991954697678219518346931337005764871657831619090378055993134873475697838551133940949077146986656017993447192874024255818830255 + (261464957999026019867510902304731689744303254272030641386326242122791947343831202163084671054829940510713710993017276601221 : Int) * 1) * (991954697678219518346931337005764871657831619090378055993134873475697838551133940949077146986656017993447192874024255818830255 : Int) = (992216162636218544366798847908069603347575922344650086634521199717820630498477772151240231657710847933957906585017273095431476 : Int) * 1 * 991954697678219518346931337005764871657831619090378055993134873475697838551133940949077146986656017993447192874024255818830255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G028082F03LogY ^ 2) * q11EdgeS004G028082F03LogH1)) = N3.frac (992216162636218544366798847908069603347575922344650086634521199717820630498477772151240231657710847933957906585017273095431476) (991954697678219518346931337005764871657831619090378055993134873475697838551133940949077146986656017993447192874024255818830255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (991954697678219518346931337005764871657831619090378055993134873475697838551133940949077146986656017993447192874024255818830255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (991954697678219518346931337005764871657831619090378055993134873475697838551133940949077146986656017993447192874024255818830255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (992216162636218544366798847908069603347575922344650086634521199717820630498477772151240231657710847933957906585017273095431476 : Int) * 991954697678219518346931337005764871657831619090378055993134873475697838551133940949077146986656017993447192874024255818830255 = (992216162636218544366798847908069603347575922344650086634521199717820630498477772151240231657710847933957906585017273095431476 : Int) * 991954697678219518346931337005764871657831619090378055993134873475697838551133940949077146986656017993447192874024255818830255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G028082F03LogY ^ 2) * q11EdgeS004G028082F03LogH1)) = q11EdgeS004G028082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082F03LogY ^ 2) 0 5 q11EdgeS004G028082F03LogH1 q11EdgeS004G028082F03LogH0 q11EdgeS004G028082F03LogH1_exact hBridge32
theorem q11EdgeS004G028082F03LogP0_exact : (q11EdgeS004G028082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G028082F03LogP0 := by
  have hBridge1 : q11EdgeS004G028082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G028082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G028082F03LogP1_exact : (q11EdgeS004G028082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G028082F03LogP1 := by
  have hBridge1 : q11EdgeS004G028082F03LogP1 = N3.frac (3615881704019455168321) (4574854939439618345717569) := rfl
  have hBridge2 : q11EdgeS004G028082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G028082F03LogY = N3.frac (-60132201889) (2138891053663) := rfl
  have hInt4 : (2138891053663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2138891053663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4574854939439618345717569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-60132201889 : Int) * (-60132201889 : Int) * (4574854939439618345717569 : Int) = (3615881704019455168321 : Int) * 2138891053663 * 2138891053663 := rfl
  have hBridge8 : (q11EdgeS004G028082F03LogY * q11EdgeS004G028082F03LogY) = N3.frac (3615881704019455168321) (4574854939439618345717569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082F03LogY ^ 2) = (q11EdgeS004G028082F03LogY * q11EdgeS004G028082F03LogY) := pow_two q11EdgeS004G028082F03LogY
  have hBridge10 : (q11EdgeS004G028082F03LogY ^ 2) = N3.frac (3615881704019455168321) (4574854939439618345717569) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4574854939439618345717569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4574854939439618345717569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3615881704019455168321 : Int) * (4574854939439618345717569 : Int) = (3615881704019455168321 : Int) * 1 * 4574854939439618345717569 := rfl
  have hBridge15 : (q11EdgeS004G028082F03LogP0 * (q11EdgeS004G028082F03LogY ^ 2)) = N3.frac (3615881704019455168321) (4574854939439618345717569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4574854939439618345717569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4574854939439618345717569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3615881704019455168321 : Int) * 4574854939439618345717569 = (3615881704019455168321 : Int) * 4574854939439618345717569 := rfl
  have hBridge19 : (q11EdgeS004G028082F03LogP0 * (q11EdgeS004G028082F03LogY ^ 2)) = q11EdgeS004G028082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082F03LogY ^ 2) 0 q11EdgeS004G028082F03LogP0 q11EdgeS004G028082F03LogP1 q11EdgeS004G028082F03LogP0_exact hBridge19
theorem q11EdgeS004G028082F03LogP2_exact : (q11EdgeS004G028082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G028082F03LogP2 := by
  have hBridge1 : q11EdgeS004G028082F03LogP2 = N3.frac (13074600497462638790360667101542398441959041) (20929297716915074041555324367338034017921515269761) := rfl
  have hBridge2 : q11EdgeS004G028082F03LogP1 = N3.frac (3615881704019455168321) (4574854939439618345717569) := rfl
  have hBridge3 : q11EdgeS004G028082F03LogY = N3.frac (-60132201889) (2138891053663) := rfl
  have hInt4 : (2138891053663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2138891053663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4574854939439618345717569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-60132201889 : Int) * (-60132201889 : Int) * (4574854939439618345717569 : Int) = (3615881704019455168321 : Int) * 2138891053663 * 2138891053663 := rfl
  have hBridge8 : (q11EdgeS004G028082F03LogY * q11EdgeS004G028082F03LogY) = N3.frac (3615881704019455168321) (4574854939439618345717569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082F03LogY ^ 2) = (q11EdgeS004G028082F03LogY * q11EdgeS004G028082F03LogY) := pow_two q11EdgeS004G028082F03LogY
  have hBridge10 : (q11EdgeS004G028082F03LogY ^ 2) = N3.frac (3615881704019455168321) (4574854939439618345717569) := hBridge9.trans hBridge8
  have hInt11 : (4574854939439618345717569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4574854939439618345717569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20929297716915074041555324367338034017921515269761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3615881704019455168321 : Int) * (3615881704019455168321 : Int) * (20929297716915074041555324367338034017921515269761 : Int) = (13074600497462638790360667101542398441959041 : Int) * 4574854939439618345717569 * 4574854939439618345717569 := rfl
  have hBridge15 : (q11EdgeS004G028082F03LogP1 * (q11EdgeS004G028082F03LogY ^ 2)) = N3.frac (13074600497462638790360667101542398441959041) (20929297716915074041555324367338034017921515269761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20929297716915074041555324367338034017921515269761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20929297716915074041555324367338034017921515269761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13074600497462638790360667101542398441959041 : Int) * 20929297716915074041555324367338034017921515269761 = (13074600497462638790360667101542398441959041 : Int) * 20929297716915074041555324367338034017921515269761 := rfl
  have hBridge19 : (q11EdgeS004G028082F03LogP1 * (q11EdgeS004G028082F03LogY ^ 2)) = q11EdgeS004G028082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082F03LogY ^ 2) 1 q11EdgeS004G028082F03LogP1 q11EdgeS004G028082F03LogP2 q11EdgeS004G028082F03LogP1_exact hBridge19
theorem q11EdgeS004G028082F03LogP3_exact : (q11EdgeS004G028082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G028082F03LogP3 := by
  have hBridge1 : q11EdgeS004G028082F03LogP3 = N3.frac (47276208726138822579033793704777159317316156829692225291642740161) (95748501039231253561900765512793500898670389767688770814569483156152131009) := rfl
  have hBridge2 : q11EdgeS004G028082F03LogP2 = N3.frac (13074600497462638790360667101542398441959041) (20929297716915074041555324367338034017921515269761) := rfl
  have hBridge3 : q11EdgeS004G028082F03LogY = N3.frac (-60132201889) (2138891053663) := rfl
  have hInt4 : (2138891053663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2138891053663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4574854939439618345717569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-60132201889 : Int) * (-60132201889 : Int) * (4574854939439618345717569 : Int) = (3615881704019455168321 : Int) * 2138891053663 * 2138891053663 := rfl
  have hBridge8 : (q11EdgeS004G028082F03LogY * q11EdgeS004G028082F03LogY) = N3.frac (3615881704019455168321) (4574854939439618345717569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082F03LogY ^ 2) = (q11EdgeS004G028082F03LogY * q11EdgeS004G028082F03LogY) := pow_two q11EdgeS004G028082F03LogY
  have hBridge10 : (q11EdgeS004G028082F03LogY ^ 2) = N3.frac (3615881704019455168321) (4574854939439618345717569) := hBridge9.trans hBridge8
  have hInt11 : (20929297716915074041555324367338034017921515269761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4574854939439618345717569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (95748501039231253561900765512793500898670389767688770814569483156152131009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13074600497462638790360667101542398441959041 : Int) * (3615881704019455168321 : Int) * (95748501039231253561900765512793500898670389767688770814569483156152131009 : Int) = (47276208726138822579033793704777159317316156829692225291642740161 : Int) * 20929297716915074041555324367338034017921515269761 * 4574854939439618345717569 := rfl
  have hBridge15 : (q11EdgeS004G028082F03LogP2 * (q11EdgeS004G028082F03LogY ^ 2)) = N3.frac (47276208726138822579033793704777159317316156829692225291642740161) (95748501039231253561900765512793500898670389767688770814569483156152131009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (95748501039231253561900765512793500898670389767688770814569483156152131009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (95748501039231253561900765512793500898670389767688770814569483156152131009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (47276208726138822579033793704777159317316156829692225291642740161 : Int) * 95748501039231253561900765512793500898670389767688770814569483156152131009 = (47276208726138822579033793704777159317316156829692225291642740161 : Int) * 95748501039231253561900765512793500898670389767688770814569483156152131009 := rfl
  have hBridge19 : (q11EdgeS004G028082F03LogP2 * (q11EdgeS004G028082F03LogY ^ 2)) = q11EdgeS004G028082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082F03LogY ^ 2) 2 q11EdgeS004G028082F03LogP2 q11EdgeS004G028082F03LogP3 q11EdgeS004G028082F03LogP2_exact hBridge19
theorem q11EdgeS004G028082F03LogP4_exact : (q11EdgeS004G028082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G028082F03LogP4 := by
  have hBridge1 : q11EdgeS004G028082F03LogP4 = N3.frac (170945178168250281725976148440501965554650251680393380664191544226259877168429921639681) (438035502923266530752626839239462516249510096761845244872406537991395886439151489312276688600997121) := rfl
  have hBridge2 : q11EdgeS004G028082F03LogP3 = N3.frac (47276208726138822579033793704777159317316156829692225291642740161) (95748501039231253561900765512793500898670389767688770814569483156152131009) := rfl
  have hBridge3 : q11EdgeS004G028082F03LogY = N3.frac (-60132201889) (2138891053663) := rfl
  have hInt4 : (2138891053663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2138891053663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4574854939439618345717569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-60132201889 : Int) * (-60132201889 : Int) * (4574854939439618345717569 : Int) = (3615881704019455168321 : Int) * 2138891053663 * 2138891053663 := rfl
  have hBridge8 : (q11EdgeS004G028082F03LogY * q11EdgeS004G028082F03LogY) = N3.frac (3615881704019455168321) (4574854939439618345717569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082F03LogY ^ 2) = (q11EdgeS004G028082F03LogY * q11EdgeS004G028082F03LogY) := pow_two q11EdgeS004G028082F03LogY
  have hBridge10 : (q11EdgeS004G028082F03LogY ^ 2) = N3.frac (3615881704019455168321) (4574854939439618345717569) := hBridge9.trans hBridge8
  have hInt11 : (95748501039231253561900765512793500898670389767688770814569483156152131009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4574854939439618345717569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (438035502923266530752626839239462516249510096761845244872406537991395886439151489312276688600997121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (47276208726138822579033793704777159317316156829692225291642740161 : Int) * (3615881704019455168321 : Int) * (438035502923266530752626839239462516249510096761845244872406537991395886439151489312276688600997121 : Int) = (170945178168250281725976148440501965554650251680393380664191544226259877168429921639681 : Int) * 95748501039231253561900765512793500898670389767688770814569483156152131009 * 4574854939439618345717569 := rfl
  have hBridge15 : (q11EdgeS004G028082F03LogP3 * (q11EdgeS004G028082F03LogY ^ 2)) = N3.frac (170945178168250281725976148440501965554650251680393380664191544226259877168429921639681) (438035502923266530752626839239462516249510096761845244872406537991395886439151489312276688600997121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (438035502923266530752626839239462516249510096761845244872406537991395886439151489312276688600997121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (438035502923266530752626839239462516249510096761845244872406537991395886439151489312276688600997121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (170945178168250281725976148440501965554650251680393380664191544226259877168429921639681 : Int) * 438035502923266530752626839239462516249510096761845244872406537991395886439151489312276688600997121 = (170945178168250281725976148440501965554650251680393380664191544226259877168429921639681 : Int) * 438035502923266530752626839239462516249510096761845244872406537991395886439151489312276688600997121 := rfl
  have hBridge19 : (q11EdgeS004G028082F03LogP3 * (q11EdgeS004G028082F03LogY ^ 2)) = q11EdgeS004G028082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082F03LogY ^ 2) 3 q11EdgeS004G028082F03LogP3 q11EdgeS004G028082F03LogP4 q11EdgeS004G028082F03LogP3_exact hBridge19
theorem q11EdgeS004G028082F03LogP5_exact : (q11EdgeS004G028082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G028082F03LogP5 := by
  have hBridge1 : q11EdgeS004G028082F03LogP5 = N3.frac (618117542128922194600729340375433726191039304563726745437084639035555999472919881681676797289216834167745601) (2003948884198423269387740074759120952844104280990662739380070451466056239497240284745610397952840440390802409846513648118849) := rfl
  have hBridge2 : q11EdgeS004G028082F03LogP4 = N3.frac (170945178168250281725976148440501965554650251680393380664191544226259877168429921639681) (438035502923266530752626839239462516249510096761845244872406537991395886439151489312276688600997121) := rfl
  have hBridge3 : q11EdgeS004G028082F03LogY = N3.frac (-60132201889) (2138891053663) := rfl
  have hInt4 : (2138891053663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2138891053663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4574854939439618345717569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-60132201889 : Int) * (-60132201889 : Int) * (4574854939439618345717569 : Int) = (3615881704019455168321 : Int) * 2138891053663 * 2138891053663 := rfl
  have hBridge8 : (q11EdgeS004G028082F03LogY * q11EdgeS004G028082F03LogY) = N3.frac (3615881704019455168321) (4574854939439618345717569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082F03LogY ^ 2) = (q11EdgeS004G028082F03LogY * q11EdgeS004G028082F03LogY) := pow_two q11EdgeS004G028082F03LogY
  have hBridge10 : (q11EdgeS004G028082F03LogY ^ 2) = N3.frac (3615881704019455168321) (4574854939439618345717569) := hBridge9.trans hBridge8
  have hInt11 : (438035502923266530752626839239462516249510096761845244872406537991395886439151489312276688600997121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4574854939439618345717569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2003948884198423269387740074759120952844104280990662739380070451466056239497240284745610397952840440390802409846513648118849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (170945178168250281725976148440501965554650251680393380664191544226259877168429921639681 : Int) * (3615881704019455168321 : Int) * (2003948884198423269387740074759120952844104280990662739380070451466056239497240284745610397952840440390802409846513648118849 : Int) = (618117542128922194600729340375433726191039304563726745437084639035555999472919881681676797289216834167745601 : Int) * 438035502923266530752626839239462516249510096761845244872406537991395886439151489312276688600997121 * 4574854939439618345717569 := rfl
  have hBridge15 : (q11EdgeS004G028082F03LogP4 * (q11EdgeS004G028082F03LogY ^ 2)) = N3.frac (618117542128922194600729340375433726191039304563726745437084639035555999472919881681676797289216834167745601) (2003948884198423269387740074759120952844104280990662739380070451466056239497240284745610397952840440390802409846513648118849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2003948884198423269387740074759120952844104280990662739380070451466056239497240284745610397952840440390802409846513648118849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2003948884198423269387740074759120952844104280990662739380070451466056239497240284745610397952840440390802409846513648118849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (618117542128922194600729340375433726191039304563726745437084639035555999472919881681676797289216834167745601 : Int) * 2003948884198423269387740074759120952844104280990662739380070451466056239497240284745610397952840440390802409846513648118849 = (618117542128922194600729340375433726191039304563726745437084639035555999472919881681676797289216834167745601 : Int) * 2003948884198423269387740074759120952844104280990662739380070451466056239497240284745610397952840440390802409846513648118849 := rfl
  have hBridge19 : (q11EdgeS004G028082F03LogP4 * (q11EdgeS004G028082F03LogY ^ 2)) = q11EdgeS004G028082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082F03LogY ^ 2) 4 q11EdgeS004G028082F03LogP4 q11EdgeS004G028082F03LogP5 q11EdgeS004G028082F03LogP4_exact hBridge19
theorem q11EdgeS004G028082F03LogP6_exact : (q11EdgeS004G028082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G028082F03LogP6 := by
  have hBridge1 : q11EdgeS004G028082F03LogP6 = N3.frac (2235039911517444553520585796897789208305091994593290136753633916691639144329524912704186926938860373788735295609384338616562305921) (9167775451259668443344909273243099568364308851570153076164106281803068947206844835010969003411296780848239504961722665636948135082284712651899358081) := rfl
  have hBridge2 : q11EdgeS004G028082F03LogP5 = N3.frac (618117542128922194600729340375433726191039304563726745437084639035555999472919881681676797289216834167745601) (2003948884198423269387740074759120952844104280990662739380070451466056239497240284745610397952840440390802409846513648118849) := rfl
  have hBridge3 : q11EdgeS004G028082F03LogY = N3.frac (-60132201889) (2138891053663) := rfl
  have hInt4 : (2138891053663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2138891053663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4574854939439618345717569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-60132201889 : Int) * (-60132201889 : Int) * (4574854939439618345717569 : Int) = (3615881704019455168321 : Int) * 2138891053663 * 2138891053663 := rfl
  have hBridge8 : (q11EdgeS004G028082F03LogY * q11EdgeS004G028082F03LogY) = N3.frac (3615881704019455168321) (4574854939439618345717569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082F03LogY ^ 2) = (q11EdgeS004G028082F03LogY * q11EdgeS004G028082F03LogY) := pow_two q11EdgeS004G028082F03LogY
  have hBridge10 : (q11EdgeS004G028082F03LogY ^ 2) = N3.frac (3615881704019455168321) (4574854939439618345717569) := hBridge9.trans hBridge8
  have hInt11 : (2003948884198423269387740074759120952844104280990662739380070451466056239497240284745610397952840440390802409846513648118849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4574854939439618345717569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9167775451259668443344909273243099568364308851570153076164106281803068947206844835010969003411296780848239504961722665636948135082284712651899358081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (618117542128922194600729340375433726191039304563726745437084639035555999472919881681676797289216834167745601 : Int) * (3615881704019455168321 : Int) * (9167775451259668443344909273243099568364308851570153076164106281803068947206844835010969003411296780848239504961722665636948135082284712651899358081 : Int) = (2235039911517444553520585796897789208305091994593290136753633916691639144329524912704186926938860373788735295609384338616562305921 : Int) * 2003948884198423269387740074759120952844104280990662739380070451466056239497240284745610397952840440390802409846513648118849 * 4574854939439618345717569 := rfl
  have hBridge15 : (q11EdgeS004G028082F03LogP5 * (q11EdgeS004G028082F03LogY ^ 2)) = N3.frac (2235039911517444553520585796897789208305091994593290136753633916691639144329524912704186926938860373788735295609384338616562305921) (9167775451259668443344909273243099568364308851570153076164106281803068947206844835010969003411296780848239504961722665636948135082284712651899358081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9167775451259668443344909273243099568364308851570153076164106281803068947206844835010969003411296780848239504961722665636948135082284712651899358081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9167775451259668443344909273243099568364308851570153076164106281803068947206844835010969003411296780848239504961722665636948135082284712651899358081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2235039911517444553520585796897789208305091994593290136753633916691639144329524912704186926938860373788735295609384338616562305921 : Int) * 9167775451259668443344909273243099568364308851570153076164106281803068947206844835010969003411296780848239504961722665636948135082284712651899358081 = (2235039911517444553520585796897789208305091994593290136753633916691639144329524912704186926938860373788735295609384338616562305921 : Int) * 9167775451259668443344909273243099568364308851570153076164106281803068947206844835010969003411296780848239504961722665636948135082284712651899358081 := rfl
  have hBridge19 : (q11EdgeS004G028082F03LogP5 * (q11EdgeS004G028082F03LogY ^ 2)) = q11EdgeS004G028082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082F03LogY ^ 2) 5 q11EdgeS004G028082F03LogP5 q11EdgeS004G028082F03LogP6 q11EdgeS004G028082F03LogP5_exact hBridge19
def q11EdgeS004G028082F03LogPositive : QI := ⟨((468597235759 : Rat) / 137438953472), ((1874388943037 : Rat) / 549755813888)⟩
theorem q11EdgeS004G028082F03LogPositive_exact : logPos q11EdgeS004G028082F03LogArgument q11EdgeS004G028082F03LogK = q11EdgeS004G028082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G028082F03LogArgument q11EdgeS004G028082F03LogK q11EdgeS004G028082F03LogDown q11EdgeS004G028082F03LogUp q11EdgeS004G028082F03LogY q11EdgeS004G028082F03LogH0 q11EdgeS004G028082F03LogP6 q11EdgeS004G028082F03LogPositive
    q11EdgeS004G028082F03LogDown_exact q11EdgeS004G028082F03LogUp_exact q11EdgeS004G028082F03LogY_exact q11EdgeS004G028082F03LogH0_exact q11EdgeS004G028082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082F03LogDown = N3.frac (1039379425887) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G028082F03LogUp = N3.frac (32480607059) (34359738368) := rfl
  have hBridge6 : q11EdgeS004G028082F03LogY = N3.frac (-60132201889) (2138891053663) := rfl
  have hBridge7 : q11EdgeS004G028082F03LogH0 = N3.frac (992216162636218544366798847908069603347575922344650086634521199717820630498477772151240231657710847933957906585017273095431476) (991954697678219518346931337005764871657831619090378055993134873475697838551133940949077146986656017993447192874024255818830255) := rfl
  have hBridge8 : q11EdgeS004G028082F03LogP6 = N3.frac (2235039911517444553520585796897789208305091994593290136753633916691639144329524912704186926938860373788735295609384338616562305921) (9167775451259668443344909273243099568364308851570153076164106281803068947206844835010969003411296780848239504961722665636948135082284712651899358081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1039379425887 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1039379425886 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G028082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2138891053663 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2138891053662 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-60132201889 : Int) * 1 < (0 : Int) * 2138891053663 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60132201888 rfl
  have hBridge16 : q11EdgeS004G028082F03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G028082F03LogY) = N3.frac (60132201889) (2138891053663) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-60132201889) (2138891053663))
  have hInt18 : (2138891053663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (991954697678219518346931337005764871657831619090378055993134873475697838551133940949077146986656017993447192874024255818830255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2121683028502929565322880327390973769845451437362055985808169861422905540922846536260013241145762615726944153395871325751357302953092974065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-60132201889 : Int) * (992216162636218544366798847908069603347575922344650086634521199717820630498477772151240231657710847933957906585017273095431476 : Int) * (2121683028502929565322880327390973769845451437362055985808169861422905540922846536260013241145762615726944153395871325751357302953092974065 : Int) = (-59664142609169951973390051991060646700760585601183885248568369338282479984223736102177319451780597851550135377598061208326733478397258164 : Int) * 2138891053663 * 991954697678219518346931337005764871657831619090378055993134873475697838551133940949077146986656017993447192874024255818830255 := rfl
  have hBridge22 : (q11EdgeS004G028082F03LogY * q11EdgeS004G028082F03LogH0) = N3.frac (-59664142609169951973390051991060646700760585601183885248568369338282479984223736102177319451780597851550135377598061208326733478397258164) (2121683028502929565322880327390973769845451437362055985808169861422905540922846536260013241145762615726944153395871325751357302953092974065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2121683028502929565322880327390973769845451437362055985808169861422905540922846536260013241145762615726944153395871325751357302953092974065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2121683028502929565322880327390973769845451437362055985808169861422905540922846536260013241145762615726944153395871325751357302953092974065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-59664142609169951973390051991060646700760585601183885248568369338282479984223736102177319451780597851550135377598061208326733478397258164 : Int) * (2121683028502929565322880327390973769845451437362055985808169861422905540922846536260013241145762615726944153395871325751357302953092974065 : Int) = (-119328285218339903946780103982121293401521171202367770497136738676564959968447472204354638903561195703100270755196122416653466956794516328 : Int) * 1 * 2121683028502929565322880327390973769845451437362055985808169861422905540922846536260013241145762615726944153395871325751357302953092974065 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G028082F03LogY * q11EdgeS004G028082F03LogH0)) = N3.frac (-119328285218339903946780103982121293401521171202367770497136738676564959968447472204354638903561195703100270755196122416653466956794516328) (2121683028502929565322880327390973769845451437362055985808169861422905540922846536260013241145762615726944153395871325751357302953092974065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2138891053663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9167775451259668443344909273243099568364308851570153076164106281803068947206844835010969003411296780848239504961722665636948135082284712651899358081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19608872894690577537402024015574072808922757060977642185038845975386483343958284469962360883869021612945690993666160508787801039669830804249378204944103423700703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (60132201889 : Int) * (2235039911517444553520585796897789208305091994593290136753633916691639144329524912704186926938860373788735295609384338616562305921 : Int) * (19608872894690577537402024015574072808922757060977642185038845975386483343958284469962360883869021612945690993666160508787801039669830804249378204944103423700703 : Int) = (134397871189339672237663330856603810571567267325601418948021933732899451985158201594183269226282044756246234629563594332685863538788952084769 : Int) * 2138891053663 * 9167775451259668443344909273243099568364308851570153076164106281803068947206844835010969003411296780848239504961722665636948135082284712651899358081 := rfl
  have hBridge32 : ((-q11EdgeS004G028082F03LogY) * q11EdgeS004G028082F03LogP6) = N3.frac (134397871189339672237663330856603810571567267325601418948021933732899451985158201594183269226282044756246234629563594332685863538788952084769) (19608872894690577537402024015574072808922757060977642185038845975386483343958284469962360883869021612945690993666160508787801039669830804249378204944103423700703) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2138891053663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2138891053663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4574854939439618345717569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-60132201889 : Int) * (-60132201889 : Int) * (4574854939439618345717569 : Int) = (3615881704019455168321 : Int) * 2138891053663 * 2138891053663 := rfl
  have hBridge37 : (q11EdgeS004G028082F03LogY * q11EdgeS004G028082F03LogY) = N3.frac (3615881704019455168321) (4574854939439618345717569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G028082F03LogY ^ 2) = (q11EdgeS004G028082F03LogY * q11EdgeS004G028082F03LogY) := pow_two q11EdgeS004G028082F03LogY
  have hBridge39 : (q11EdgeS004G028082F03LogY ^ 2) = N3.frac (3615881704019455168321) (4574854939439618345717569) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4574854939439618345717569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4574854939439618345717569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4574854939439618345717569 - (3615881704019455168321 : Int) * 1) * (4574854939439618345717569 : Int) = (4571239057735598890549248 : Int) * 1 * 4574854939439618345717569 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G028082F03LogY ^ 2)) = N3.frac (4571239057735598890549248) (4574854939439618345717569) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (19608872894690577537402024015574072808922757060977642185038845975386483343958284469962360883869021612945690993666160508787801039669830804249378204944103423700703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4574854939439618345717569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (19593374400055239494521023996657447523850817655439366630625153944592410974091993387259480293973073949457282065183981160229817523618711967616538316012915550846976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4571239057735598890549248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (134397871189339672237663330856603810571567267325601418948021933732899451985158201594183269226282044756246234629563594332685863538788952084769 : Int) * 4574854939439618345717569 * (19593374400055239494521023996657447523850817655439366630625153944592410974091993387259480293973073949457282065183981160229817523618711967616538316012915550846976 : Int) = (134397871189339672237663330856603810571567267325601418948021933732899451985158201594183269226282044756246234629563594332685863538788952084769 : Int) * 19608872894690577537402024015574072808922757060977642185038845975386483343958284469962360883869021612945690993666160508787801039669830804249378204944103423700703 * (4571239057735598890549248 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G028082F03LogY) * q11EdgeS004G028082F03LogP6) / ((1 : Rat) - (q11EdgeS004G028082F03LogY ^ 2))) = N3.frac (134397871189339672237663330856603810571567267325601418948021933732899451985158201594183269226282044756246234629563594332685863538788952084769) (19593374400055239494521023996657447523850817655439366630625153944592410974091993387259480293973073949457282065183981160229817523618711967616538316012915550846976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19593374400055239494521023996657447523850817655439366630625153944592410974091993387259480293973073949457282065183981160229817523618711967616538316012915550846976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (9796687200027619747260511998328723761925408827719683315312576972296205487045996693629740146986536974728641032591990580114908761809355983808269158006457775423488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (134397871189339672237663330856603810571567267325601418948021933732899451985158201594183269226282044756246234629563594332685863538788952084769 : Int) * (9796687200027619747260511998328723761925408827719683315312576972296205487045996693629740146986536974728641032591990580114908761809355983808269158006457775423488 : Int) = (134397871189339672237663330856603810571567267325601418948021933732899451985158201594183269226282044756246234629563594332685863538788952084769 : Int) * 1 * 19593374400055239494521023996657447523850817655439366630625153944592410974091993387259480293973073949457282065183981160229817523618711967616538316012915550846976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G028082F03LogY) * q11EdgeS004G028082F03LogP6) / ((1 : Rat) - (q11EdgeS004G028082F03LogY ^ 2)))) = N3.frac (134397871189339672237663330856603810571567267325601418948021933732899451985158201594183269226282044756246234629563594332685863538788952084769) (9796687200027619747260511998328723761925408827719683315312576972296205487045996693629740146986536974728641032591990580114908761809355983808269158006457775423488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS004G028082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS004G028082F03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G028082F03LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G028082F03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((32480607059 : Int) * 1099511627776 - (1039379425887 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G028082F03LogUp - q11EdgeS004G028082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1039379425887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1039379425887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1039379425887 : Int) = (1 : Int) * 1099511627776 * (1039379425887 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G028082F03LogUp - q11EdgeS004G028082F03LogDown) / q11EdgeS004G028082F03LogDown) = N3.frac (1) (1039379425887) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2121683028502929565322880327390973769845451437362055985808169861422905540922846536260013241145762615726944153395871325751357302953092974065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (9796687200027619747260511998328723761925408827719683315312576972296205487045996693629740146986536974728641032591990580114908761809355983808269158006457775423488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (146950308000414296208907679974930856428881132415795249729688654584443082305689950404446102204798054620929615488879858701723631427140339757124037370096866631352320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-119328285218339903946780103982121293401521171202367770497136738676564959968447472204354638903561195703100270755196122416653466956794516328 : Int) * 9796687200027619747260511998328723761925408827719683315312576972296205487045996693629740146986536974728641032591990580114908761809355983808269158006457775423488 - (134397871189339672237663330856603810571567267325601418948021933732899451985158201594183269226282044756246234629563594332685863538788952084769 : Int) * 2121683028502929565322880327390973769845451437362055985808169861422905540922846536260013241145762615726944153395871325751357302953092974065) * (146950308000414296208907679974930856428881132415795249729688654584443082305689950404446102204798054620929615488879858701723631427140339757124037370096866631352320 : Int) = (-8264819970949831757181191154190926981060162733093642876462663011368004041252468181808312348636002674590633022912471714218204160066217433401645987688639590727919 : Int) * 2121683028502929565322880327390973769845451437362055985808169861422905540922846536260013241145762615726944153395871325751357302953092974065 * 9796687200027619747260511998328723761925408827719683315312576972296205487045996693629740146986536974728641032591990580114908761809355983808269158006457775423488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G028082F03LogY * q11EdgeS004G028082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G028082F03LogY) * q11EdgeS004G028082F03LogP6) / ((1 : Rat) - (q11EdgeS004G028082F03LogY ^ 2))))) = N3.frac (-8264819970949831757181191154190926981060162733093642876462663011368004041252468181808312348636002674590633022912471714218204160066217433401645987688639590727919) (146950308000414296208907679974930856428881132415795249729688654584443082305689950404446102204798054620929615488879858701723631427140339757124037370096866631352320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G028082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (146950308000414296208907679974930856428881132415795249729688654584443082305689950404446102204798054620929615488879858701723631427140339757124037370096866631352320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2802854690559659885576394652842156532838461540523438448518536655129300733674811370934412044616662113588898000505063222918007496397787852423172709848344166400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-8264819970949831757181191154190926981060162733093642876462663011368004041252468181808312348636002674590633022912471714218204160066217433401645987688639590727919 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 146950308000414296208907679974930856428881132415795249729688654584443082305689950404446102204798054620929615488879858701723631427140339757124037370096866631352320) * (2802854690559659885576394652842156532838461540523438448518536655129300733674811370934412044616662113588898000505063222918007496397787852423172709848344166400000000000000000000 : Int) = (9556315200682904966322731464292021691093642058262537534514688530820512091141396590910412768784075783408208651231289030471250880674775809374145989660726284929231388436542253069 : Int) * 146950308000414296208907679974930856428881132415795249729688654584443082305689950404446102204798054620929615488879858701723631427140339757124037370096866631352320 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G028082F03LogY * q11EdgeS004G028082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G028082F03LogY) * q11EdgeS004G028082F03LogP6) / ((1 : Rat) - (q11EdgeS004G028082F03LogY ^ 2))))) + ((q11EdgeS004G028082F03LogK : Rat) * L2.lo)) = N3.frac (9556315200682904966322731464292021691093642058262537534514688530820512091141396590910412768784075783408208651231289030471250880674775809374145989660726284929231388436542253069) (2802854690559659885576394652842156532838461540523438448518536655129300733674811370934412044616662113588898000505063222918007496397787852423172709848344166400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2121683028502929565322880327390973769845451437362055985808169861422905540922846536260013241145762615726944153395871325751357302953092974065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (9796687200027619747260511998328723761925408827719683315312576972296205487045996693629740146986536974728641032591990580114908761809355983808269158006457775423488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (146950308000414296208907679974930856428881132415795249729688654584443082305689950404446102204798054620929615488879858701723631427140339757124037370096866631352320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-119328285218339903946780103982121293401521171202367770497136738676564959968447472204354638903561195703100270755196122416653466956794516328 : Int) * 9796687200027619747260511998328723761925408827719683315312576972296205487045996693629740146986536974728641032591990580114908761809355983808269158006457775423488 + (134397871189339672237663330856603810571567267325601418948021933732899451985158201594183269226282044756246234629563594332685863538788952084769 : Int) * 2121683028502929565322880327390973769845451437362055985808169861422905540922846536260013241145762615726944153395871325751357302953092974065) * (146950308000414296208907679974930856428881132415795249729688654584443082305689950404446102204798054620929615488879858701723631427140339757124037370096866631352320 : Int) = (-8264819970949831753149255018510736813930262807395528559315644991599961472811810169821328789081256626765134946124010371530817121179309603421070081524971028184849 : Int) * 2121683028502929565322880327390973769845451437362055985808169861422905540922846536260013241145762615726944153395871325751357302953092974065 * 9796687200027619747260511998328723761925408827719683315312576972296205487045996693629740146986536974728641032591990580114908761809355983808269158006457775423488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G028082F03LogY * q11EdgeS004G028082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G028082F03LogY) * q11EdgeS004G028082F03LogP6) / ((1 : Rat) - (q11EdgeS004G028082F03LogY ^ 2))))) = N3.frac (-8264819970949831753149255018510736813930262807395528559315644991599961472811810169821328789081256626765134946124010371530817121179309603421070081524971028184849) (146950308000414296208907679974930856428881132415795249729688654584443082305689950404446102204798054620929615488879858701723631427140339757124037370096866631352320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (146950308000414296208907679974930856428881132415795249729688654584443082305689950404446102204798054620929615488879858701723631427140339757124037370096866631352320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1039379425887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (146950308000414296208907679974930856428881132415795249729688654584443082305689950404446102204798054620929615488879858701723631427140339757124037370096866631352320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-8264819970949831753149255018510736813930262807395528559315644991599961472811810169821328789081256626765134946124010371530817121179309603421070081524971028184849 : Int) * 1039379425887 + (1 : Int) * 146950308000414296208907679974930856428881132415795249729688654584443082305689950404446102204798054620929615488879858701723631427140339757124037370096866631352320) * (146950308000414296208907679974930856428881132415795249729688654584443082305689950404446102204798054620929615488879858701723631427140339757124037370096866631352320 : Int) = (-8264819970808449016161741716040867948973505391101438165749371471574871460738319065649718560213942047010499123523839465855511623028114572244625207119633022025489 : Int) * 146950308000414296208907679974930856428881132415795249729688654584443082305689950404446102204798054620929615488879858701723631427140339757124037370096866631352320 * 1039379425887 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G028082F03LogY * q11EdgeS004G028082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G028082F03LogY) * q11EdgeS004G028082F03LogP6) / ((1 : Rat) - (q11EdgeS004G028082F03LogY ^ 2))))) + ((q11EdgeS004G028082F03LogUp - q11EdgeS004G028082F03LogDown) / q11EdgeS004G028082F03LogDown)) = N3.frac (-8264819970808449016161741716040867948973505391101438165749371471574871460738319065649718560213942047010499123523839465855511623028114572244625207119633022025489) (146950308000414296208907679974930856428881132415795249729688654584443082305689950404446102204798054620929615488879858701723631427140339757124037370096866631352320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G028082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (146950308000414296208907679974930856428881132415795249729688654584443082305689950404446102204798054620929615488879858701723631427140339757124037370096866631352320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2802854690559659885576394652842156532838461540523438448518536655129300733674811370934412044616662113588898000505063222918007496397787852423172709848344166400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-8264819970808449016161741716040867948973505391101438165749371471574871460738319065649718560213942047010499123523839465855511623028114572244625207119633022025489 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 146950308000414296208907679974930856428881132415795249729688654584443082305689950404446102204798054620929615488879858701723631427140339757124037370096866631352320) * (2802854690559659885576394652842156532838461540523438448518536655129300733674811370934412044616662113588898000505063222918007496397787852423172709848344166400000000000000000000 : Int) = (9556315200685601628114613044228089854262190561029468286178997025424090827049191398136227763595143562560170252687218262524384666198810350593201908119754686637606369112248817651 : Int) * 146950308000414296208907679974930856428881132415795249729688654584443082305689950404446102204798054620929615488879858701723631427140339757124037370096866631352320 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G028082F03LogY * q11EdgeS004G028082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G028082F03LogY) * q11EdgeS004G028082F03LogP6) / ((1 : Rat) - (q11EdgeS004G028082F03LogY ^ 2))))) + ((q11EdgeS004G028082F03LogUp - q11EdgeS004G028082F03LogDown) / q11EdgeS004G028082F03LogDown)) + ((q11EdgeS004G028082F03LogK : Rat) * L2.hi)) = N3.frac (9556315200685601628114613044228089854262190561029468286178997025424090827049191398136227763595143562560170252687218262524384666198810350593201908119754686637606369112248817651) (2802854690559659885576394652842156532838461540523438448518536655129300733674811370934412044616662113588898000505063222918007496397787852423172709848344166400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2802854690559659885576394652842156532838461540523438448518536655129300733674811370934412044616662113588898000505063222918007496397787852423172709848344166400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3748777886072 : Int) * 2802854690559659885576394652842156532838461540523438448518536655129300733674811370934412044616662113588898000505063222918007496397787852423172709848344166400000000000000000000 ≤ (9556315200682904966322731464292021691093642058262537534514688530820512091141396590910412768784075783408208651231289030471250880674775809374145989660726284929231388436542253069 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 161465887446783309428915124377917384409523528415726581633494007748600045031661215568339114421315614161571412898474453247991204773042889092163694423370483615116352898721644544 rfl
  have hInt115 : (9556315200682904966322731464292021691093642058262537534514688530820512091141396590910412768784075783408208651231289030471250880674775809374145989660726284929231388436542253069 : Int) * 1099511627776 < ((3748777886072 : Int)+1) * 2802854690559659885576394652842156532838461540523438448518536655129300733674811370934412044616662113588898000505063222918007496397787852423172709848344166400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2641388803112876576147479528464239148428938012107711866885042647380700688643150155366072930195346499427326587606588769670016291624744963331009015424973682784883647101278355455 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G028082F03LogY * q11EdgeS004G028082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G028082F03LogY) * q11EdgeS004G028082F03LogP6) / ((1 : Rat) - (q11EdgeS004G028082F03LogY ^ 2))))) + ((q11EdgeS004G028082F03LogK : Rat) * L2.lo))) = N3.frac (3748777886072) 1099511627776 := root129_rdn_cert (3748777886072 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2802854690559659885576394652842156532838461540523438448518536655129300733674811370934412044616662113588898000505063222918007496397787852423172709848344166400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3748777886074 : Int)-1) * 2802854690559659885576394652842156532838461540523438448518536655129300733674811370934412044616662113588898000505063222918007496397787852423172709848344166400000000000000000000 < (9556315200685601628114613044228089854262190561029468286178997025424090827049191398136227763595143562560170252687218262524384666198810350593201908119754686637606369112248817651 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 323622193240184321189488570276894976046732693787342156119925105579188850812821597580054505843230780829194873796174273762067294988795331522034510366020571753785555382410674175 rfl
  have hInt119 : (9556315200685601628114613044228089854262190561029468286178997025424090827049191398136227763595143562560170252687218262524384666198810350593201908119754686637606369112248817651 : Int) * 1099511627776 ≤ (3748777886074 : Int) * 2802854690559659885576394652842156532838461540523438448518536655129300733674811370934412044616662113588898000505063222918007496397787852423172709848344166400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2479232497319475564386906082565261556791728846736096292398611549550111882861989773354357538773431332759703126708888949155940201408992520901138199482323594646214444617589325824 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G028082F03LogY * q11EdgeS004G028082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G028082F03LogY) * q11EdgeS004G028082F03LogP6) / ((1 : Rat) - (q11EdgeS004G028082F03LogY ^ 2))))) + ((q11EdgeS004G028082F03LogUp - q11EdgeS004G028082F03LogDown) / q11EdgeS004G028082F03LogDown)) + ((q11EdgeS004G028082F03LogK : Rat) * L2.hi))) = N3.frac (3748777886074) 1099511627776 := root129_rup_cert (3748777886074 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G028082F03LogPositive.lo = N3.frac (468597235759) (137438953472) := rfl
  have hBridge122 : q11EdgeS004G028082F03LogPositive.hi = N3.frac (1874388943037) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3748777886072 : Int) * 137438953472 = (468597235759 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G028082F03LogY * q11EdgeS004G028082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G028082F03LogY) * q11EdgeS004G028082F03LogP6) / ((1 : Rat) - (q11EdgeS004G028082F03LogY ^ 2))))) + ((q11EdgeS004G028082F03LogK : Rat) * L2.lo))) = q11EdgeS004G028082F03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3748777886074 : Int) * 549755813888 = (1874388943037 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G028082F03LogY * q11EdgeS004G028082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G028082F03LogY) * q11EdgeS004G028082F03LogP6) / ((1 : Rat) - (q11EdgeS004G028082F03LogY ^ 2))))) + ((q11EdgeS004G028082F03LogUp - q11EdgeS004G028082F03LogDown) / q11EdgeS004G028082F03LogDown)) + ((q11EdgeS004G028082F03LogK : Rat) * L2.hi))) = q11EdgeS004G028082F03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G028082F03LogValue : QI := ⟨((468597235759 : Rat) / 137438953472), ((1874388943037 : Rat) / 549755813888)⟩
theorem q11EdgeS004G028082F03LogValue_exact : logI q11EdgeS004G028082F03LogArgument = q11EdgeS004G028082F03LogValue := by
  refine q11LogI082_exact q11EdgeS004G028082F03LogArgument q11EdgeS004G028082F03LogK q11EdgeS004G028082F03LogPositive q11EdgeS004G028082F03LogValue q11EdgeS004G028082F03LogK_exact q11EdgeS004G028082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082F03LogArgument = N3.frac (1145757334788154714569512874444185903747466841) (37876372454591236829372080539739446025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (37876372454591236829372080539739446025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37876372454591236829372080539739446024999999 rfl
  have hInt7 : (0 : Int) * 37876372454591236829372080539739446025000000 < (1145757334788154714569512874444185903747466841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1145757334788154714569512874444185903747466840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G028082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G028082F03LogPositive.lo = N3.frac (468597235759) (137438953472) := rfl
  have hBridge10 : q11EdgeS004G028082F03LogPositive.hi = N3.frac (1874388943037) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G028082F03LogValue.lo = N3.frac (468597235759) (137438953472) := rfl
  have hBridge12 : q11EdgeS004G028082F03LogValue.hi = N3.frac (1874388943037) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (468597235759 : Int) * 137438953472 = (468597235759 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS004G028082F03LogPositive.lo = q11EdgeS004G028082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1874388943037 : Int) * 549755813888 = (1874388943037 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G028082F03LogPositive.hi = q11EdgeS004G028082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G028082F03AtanMagnitude : Rat := ((33398936482430670829221 : Rat) / 5501670349150000000000)
def q11EdgeS004G028082F03AtanReduced : Rat := ((5501670349150000000000 : Rat) / 33398936482430670829221)
def q11EdgeS004G028082F03AtanRatio : Rat := ((-11392255085830670829221 : Rat) / 139097416278872683316884)
def q11EdgeS004G028082F03AtanDown : Rat := ((-45025699501 : Rat) / 549755813888)
def q11EdgeS004G028082F03AtanUp : Rat := ((-90051399001 : Rat) / 1099511627776)
def q11EdgeS004G028082F03AtanIndex : Nat := 1
theorem q11EdgeS004G028082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G028082F03AtanArgument = q11EdgeS004G028082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G028082F03AtanArgument = N3.frac (33398936482430670829221) (5501670349150000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5501670349150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5501670349149999999999 rfl
  have hInt5 : (0 : Int) * 5501670349150000000000 ≤ (33398936482430670829221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33398936482430670829221 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G028082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G028082F03AtanMagnitude = N3.frac (33398936482430670829221) (5501670349150000000000) := rfl
  have hInt8 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (33398936482430670829221 : Int) * 5501670349150000000000 = (33398936482430670829221 : Int) * 5501670349150000000000 := rfl
  have hBridge11 : q11EdgeS004G028082F03AtanArgument = q11EdgeS004G028082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G028082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G028082F03AtanMagnitude = q11EdgeS004G028082F03AtanReduced := by
  have hBridge1 : q11EdgeS004G028082F03AtanMagnitude = N3.frac (33398936482430670829221) (5501670349150000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5501670349150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5501670349149999999999 rfl
  have hInt5 : (1 : Int) * 5501670349150000000000 < (33398936482430670829221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27897266133280670829220 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G028082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (33398936482430670829221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (33398936482430670829221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5501670349150000000000 * (33398936482430670829221 : Int) = (5501670349150000000000 : Int) * 1 * (33398936482430670829221 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G028082F03AtanMagnitude) = N3.frac (5501670349150000000000) (33398936482430670829221) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G028082F03AtanReduced = N3.frac (5501670349150000000000) (33398936482430670829221) := rfl
  have hInt14 : (33398936482430670829221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (33398936482430670829221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5501670349150000000000 : Int) * 33398936482430670829221 = (5501670349150000000000 : Int) * 33398936482430670829221 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G028082F03AtanMagnitude) = q11EdgeS004G028082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G028082F03AtanIndex_exact : atIdx q11EdgeS004G028082F03AtanReduced = q11EdgeS004G028082F03AtanIndex := by
  have hBridge1 : q11EdgeS004G028082F03AtanReduced = N3.frac (5501670349150000000000) (33398936482430670829221) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (33398936482430670829221 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33398936482430670829220 rfl
  have hInt12 : (1 : Int) * 33398936482430670829221 ≤ (5501670349150000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10614426310769329170779 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G028082F03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (33398936482430670829221 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33398936482430670829220 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (5501670349150000000000 : Int) * 8 < (3 : Int) * 33398936482430670829221 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56183446654092012487662 rfl
  have hBridge25 : q11EdgeS004G028082F03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G028082F03AtanIndex]
theorem q11EdgeS004G028082F03AtanRatio_exact : (q11EdgeS004G028082F03AtanReduced - (q11EdgeS004G028082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G028082F03AtanReduced * ((q11EdgeS004G028082F03AtanIndex : Rat) / 4)) = q11EdgeS004G028082F03AtanRatio := by
  have hBridge1 : q11EdgeS004G028082F03AtanReduced = N3.frac (5501670349150000000000) (33398936482430670829221) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G028082F03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G028082F03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G028082F03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G028082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (33398936482430670829221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (133595745929722683316884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5501670349150000000000 : Int) * 4 - (1 : Int) * 33398936482430670829221) * (133595745929722683316884 : Int) = (-11392255085830670829221 : Int) * 33398936482430670829221 * 4 := rfl
  have hBridge16 : (q11EdgeS004G028082F03AtanReduced - ((q11EdgeS004G028082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-11392255085830670829221) (133595745929722683316884) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (33398936482430670829221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (33398936482430670829221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5501670349150000000000 : Int) * (1 : Int) * (33398936482430670829221 : Int) = (1375417587287500000000 : Int) * 33398936482430670829221 * 4 := rfl
  have hBridge22 : (q11EdgeS004G028082F03AtanReduced * ((q11EdgeS004G028082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (1375417587287500000000) (33398936482430670829221) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (33398936482430670829221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33398936482430670829221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 33398936482430670829221 + (1375417587287500000000 : Int) * 1) * (33398936482430670829221 : Int) = (34774354069718170829221 : Int) * 1 * 33398936482430670829221 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G028082F03AtanReduced * ((q11EdgeS004G028082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (34774354069718170829221) (33398936482430670829221) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (133595745929722683316884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (33398936482430670829221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (139097416278872683316884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34774354069718170829221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-11392255085830670829221 : Int) * 33398936482430670829221 * (139097416278872683316884 : Int) = (-11392255085830670829221 : Int) * 133595745929722683316884 * (34774354069718170829221 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G028082F03AtanReduced - ((q11EdgeS004G028082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G028082F03AtanReduced * ((q11EdgeS004G028082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-11392255085830670829221) (139097416278872683316884) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G028082F03AtanRatio = N3.frac (-11392255085830670829221) (139097416278872683316884) := rfl
  have hInt35 : (139097416278872683316884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (139097416278872683316884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-11392255085830670829221 : Int) * 139097416278872683316884 = (-11392255085830670829221 : Int) * 139097416278872683316884 := rfl
  have hBridge38 : ((q11EdgeS004G028082F03AtanReduced - ((q11EdgeS004G028082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G028082F03AtanReduced * ((q11EdgeS004G028082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G028082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G028082F03AtanDown_exact : rdn q11EdgeS004G028082F03AtanRatio = q11EdgeS004G028082F03AtanDown := by
  have hBridge1 : q11EdgeS004G028082F03AtanRatio = N3.frac (-11392255085830670829221) (139097416278872683316884) := rfl
  have hInt2 : 0 < (139097416278872683316884 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-90051399002 : Int) * 139097416278872683316884 ≤ (-11392255085830670829221 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14958631584288471307272 rfl
  have hInt4 : (-11392255085830670829221 : Int) * 1099511627776 < ((-90051399002 : Int)+1) * 139097416278872683316884 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 124138784694584212009611 rfl
  have hBridge5 : (rdn q11EdgeS004G028082F03AtanRatio) = N3.frac (-90051399002) 1099511627776 := root129_rdn_cert (-90051399002 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G028082F03AtanDown = N3.frac (-45025699501) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-90051399002 : Int) * 549755813888 = (-45025699501 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G028082F03AtanRatio) = q11EdgeS004G028082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G028082F03AtanUp_exact : rup q11EdgeS004G028082F03AtanRatio = q11EdgeS004G028082F03AtanUp := by
  have hBridge1 : q11EdgeS004G028082F03AtanRatio = N3.frac (-11392255085830670829221) (139097416278872683316884) := rfl
  have hInt2 : 0 < (139097416278872683316884 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-90051399001 : Int)-1) * 139097416278872683316884 < (-11392255085830670829221 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14958631584288471307271 rfl
  have hInt4 : (-11392255085830670829221 : Int) * 1099511627776 ≤ (-90051399001 : Int) * 139097416278872683316884 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 124138784694584212009612 rfl
  have hBridge5 : (rup q11EdgeS004G028082F03AtanRatio) = N3.frac (-90051399001) 1099511627776 := root129_rup_cert (-90051399001 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G028082F03AtanUp = N3.frac (-90051399001) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-90051399001 : Int) * 1099511627776 = (-90051399001 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G028082F03AtanRatio) = q11EdgeS004G028082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G028082F03AtanH0 : Rat := ((8718329984287309841296105703447187573194314634518673098273619412691969179637516463640553650571667058407347014235878895597 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS004G028082F03AtanH1 : Rat := ((9598371794000404612862730754688175075986494094953263228714636778433564704252998704960975365233563 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS004G028082F03AtanH2 : Rat := ((19040451080053451665386798728747676771706056021824854325318905613744204317 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G028082F03AtanH3 : Rat := ((8996121029360924086345714445561315083762818977839 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G028082F03AtanH4 : Rat := ((3306300181400241065600975 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G028082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G028082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G028082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G028082F03AtanP1 : Rat := ((2027313615554351649001 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G028082F03AtanP2 : Rat := ((4110000495812057516342162647980127904298001 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G028082F03AtanP3 : Rat := ((8332259965094920236291893013557499919475087030210106169657947001 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G028082F03AtanP4 : Rat := ((16892104075575358613928955554985474629746718919346803757878016106720885407128612596001 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G028082F03AtanP5 : Rat := ((34245592587775079225917413014825380083490444254372605724988410947322965764093815196221825486697453768245001 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G028082F03AtanP6 : Rat := ((69426556125923601394455570273114426412618442668637617697533471119051435015989396302437677779826670753733328069003192594124894001 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G028082F03AtanH6_exact : hsum (-q11EdgeS004G028082F03AtanDown ^ 2) 6 0 = q11EdgeS004G028082F03AtanH6 := by
  have hBridge1 : q11EdgeS004G028082F03AtanDown = N3.frac (-45025699501) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-45025699501 : Int) * (-45025699501 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2027313615554351649001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G028082F03AtanDown * q11EdgeS004G028082F03AtanDown) = N3.frac (2027313615554351649001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082F03AtanDown ^ 2) = (q11EdgeS004G028082F03AtanDown * q11EdgeS004G028082F03AtanDown) := pow_two q11EdgeS004G028082F03AtanDown
  have hBridge8 : (q11EdgeS004G028082F03AtanDown ^ 2) = N3.frac (2027313615554351649001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082F03AtanDown ^ 2)) = N3.frac (-2027313615554351649001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2027313615554351649001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G028082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G028082F03AtanH5_exact : hsum (-q11EdgeS004G028082F03AtanDown ^ 2) 5 1 = q11EdgeS004G028082F03AtanH5 := by
  have hBridge1 : q11EdgeS004G028082F03AtanDown = N3.frac (-45025699501) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-45025699501 : Int) * (-45025699501 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2027313615554351649001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G028082F03AtanDown * q11EdgeS004G028082F03AtanDown) = N3.frac (2027313615554351649001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082F03AtanDown ^ 2) = (q11EdgeS004G028082F03AtanDown * q11EdgeS004G028082F03AtanDown) := pow_two q11EdgeS004G028082F03AtanDown
  have hBridge8 : (q11EdgeS004G028082F03AtanDown ^ 2) = N3.frac (2027313615554351649001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082F03AtanDown ^ 2)) = N3.frac (-2027313615554351649001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2027313615554351649001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2027313615554351649001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G028082F03AtanDown ^ 2)) * q11EdgeS004G028082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G028082F03AtanDown ^ 2)) * q11EdgeS004G028082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G028082F03AtanDown ^ 2)) * q11EdgeS004G028082F03AtanH6)) = q11EdgeS004G028082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082F03AtanDown ^ 2) 5 0 q11EdgeS004G028082F03AtanH6 q11EdgeS004G028082F03AtanH5 q11EdgeS004G028082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0160298dbe72cda9 : q11EdgeS004G028082F03AtanH4 = N3.frac (3306300181400241065600975) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G028082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082F03AtanH4_exact : hsum (-q11EdgeS004G028082F03AtanDown ^ 2) 4 2 = q11EdgeS004G028082F03AtanH4 := by
  have hBridge1 : q11EdgeS004G028082F03AtanDown = N3.frac (-45025699501) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-45025699501 : Int) * (-45025699501 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2027313615554351649001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G028082F03AtanDown * q11EdgeS004G028082F03AtanDown) = N3.frac (2027313615554351649001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082F03AtanDown ^ 2) = (q11EdgeS004G028082F03AtanDown * q11EdgeS004G028082F03AtanDown) := pow_two q11EdgeS004G028082F03AtanDown
  have hBridge8 : (q11EdgeS004G028082F03AtanDown ^ 2) = N3.frac (2027313615554351649001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082F03AtanDown ^ 2)) = N3.frac (-2027313615554351649001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2027313615554351649001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082F03AtanH4 = N3.frac (3306300181400241065600975) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0160298dbe72cda9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2027313615554351649001 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2027313615554351649001 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G028082F03AtanDown ^ 2)) * q11EdgeS004G028082F03AtanH5) = N3.frac (-2027313615554351649001) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2027313615554351649001 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3306300181400241065600975 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G028082F03AtanDown ^ 2)) * q11EdgeS004G028082F03AtanH5)) = N3.frac (3306300181400241065600975) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3306300181400241065600975 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3306300181400241065600975 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G028082F03AtanDown ^ 2)) * q11EdgeS004G028082F03AtanH5)) = q11EdgeS004G028082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082F03AtanDown ^ 2) 4 1 q11EdgeS004G028082F03AtanH5 q11EdgeS004G028082F03AtanH4 q11EdgeS004G028082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_62f1164fc2342f39 : q11EdgeS004G028082F03AtanH3 = N3.frac (8996121029360924086345714445561315083762818977839) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G028082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082F03AtanH3_exact : hsum (-q11EdgeS004G028082F03AtanDown ^ 2) 3 3 = q11EdgeS004G028082F03AtanH3 := by
  have hBridge1 : q11EdgeS004G028082F03AtanDown = N3.frac (-45025699501) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-45025699501 : Int) * (-45025699501 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2027313615554351649001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G028082F03AtanDown * q11EdgeS004G028082F03AtanDown) = N3.frac (2027313615554351649001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082F03AtanDown ^ 2) = (q11EdgeS004G028082F03AtanDown * q11EdgeS004G028082F03AtanDown) := pow_two q11EdgeS004G028082F03AtanDown
  have hBridge8 : (q11EdgeS004G028082F03AtanDown ^ 2) = N3.frac (2027313615554351649001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082F03AtanDown ^ 2)) = N3.frac (-2027313615554351649001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2027313615554351649001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082F03AtanH3 = N3.frac (8996121029360924086345714445561315083762818977839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_62f1164fc2342f39
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082F03AtanH4 = N3.frac (3306300181400241065600975) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0160298dbe72cda9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2027313615554351649001 : Int) * (3306300181400241065600975 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-6702907374862531434226493838669442908323375975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G028082F03AtanDown ^ 2)) * q11EdgeS004G028082F03AtanH4) = N3.frac (-6702907374862531434226493838669442908323375975) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-6702907374862531434226493838669442908323375975 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8996121029360924086345714445561315083762818977839 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G028082F03AtanDown ^ 2)) * q11EdgeS004G028082F03AtanH4)) = N3.frac (8996121029360924086345714445561315083762818977839) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8996121029360924086345714445561315083762818977839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8996121029360924086345714445561315083762818977839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G028082F03AtanDown ^ 2)) * q11EdgeS004G028082F03AtanH4)) = q11EdgeS004G028082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082F03AtanDown ^ 2) 3 2 q11EdgeS004G028082F03AtanH4 q11EdgeS004G028082F03AtanH3 q11EdgeS004G028082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ed5872d1eabfb258 : q11EdgeS004G028082F03AtanH2 = N3.frac (19040451080053451665386798728747676771706056021824854325318905613744204317) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G028082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082F03AtanH2_exact : hsum (-q11EdgeS004G028082F03AtanDown ^ 2) 2 4 = q11EdgeS004G028082F03AtanH2 := by
  have hBridge1 : q11EdgeS004G028082F03AtanDown = N3.frac (-45025699501) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-45025699501 : Int) * (-45025699501 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2027313615554351649001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G028082F03AtanDown * q11EdgeS004G028082F03AtanDown) = N3.frac (2027313615554351649001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082F03AtanDown ^ 2) = (q11EdgeS004G028082F03AtanDown * q11EdgeS004G028082F03AtanDown) := pow_two q11EdgeS004G028082F03AtanDown
  have hBridge8 : (q11EdgeS004G028082F03AtanDown ^ 2) = N3.frac (2027313615554351649001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082F03AtanDown ^ 2)) = N3.frac (-2027313615554351649001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2027313615554351649001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082F03AtanH2 = N3.frac (19040451080053451665386798728747676771706056021824854325318905613744204317) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ed5872d1eabfb258
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082F03AtanH3 = N3.frac (8996121029360924086345714445561315083762818977839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_62f1164fc2342f39
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2027313615554351649001 : Int) * (8996121029360924086345714445561315083762818977839 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-18237958649998230676468904296847556497683609806291441118322306925488839 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G028082F03AtanDown ^ 2)) * q11EdgeS004G028082F03AtanH3) = N3.frac (-18237958649998230676468904296847556497683609806291441118322306925488839) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-18237958649998230676468904296847556497683609806291441118322306925488839 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19040451080053451665386798728747676771706056021824854325318905613744204317 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G028082F03AtanDown ^ 2)) * q11EdgeS004G028082F03AtanH3)) = N3.frac (19040451080053451665386798728747676771706056021824854325318905613744204317) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19040451080053451665386798728747676771706056021824854325318905613744204317 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19040451080053451665386798728747676771706056021824854325318905613744204317 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G028082F03AtanDown ^ 2)) * q11EdgeS004G028082F03AtanH3)) = q11EdgeS004G028082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082F03AtanDown ^ 2) 2 3 q11EdgeS004G028082F03AtanH3 q11EdgeS004G028082F03AtanH2 q11EdgeS004G028082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b995d697bbb97501 : q11EdgeS004G028082F03AtanH1 = N3.frac (9598371794000404612862730754688175075986494094953263228714636778433564704252998704960975365233563) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G028082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082F03AtanH1_exact : hsum (-q11EdgeS004G028082F03AtanDown ^ 2) 1 5 = q11EdgeS004G028082F03AtanH1 := by
  have hBridge1 : q11EdgeS004G028082F03AtanDown = N3.frac (-45025699501) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-45025699501 : Int) * (-45025699501 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2027313615554351649001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G028082F03AtanDown * q11EdgeS004G028082F03AtanDown) = N3.frac (2027313615554351649001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082F03AtanDown ^ 2) = (q11EdgeS004G028082F03AtanDown * q11EdgeS004G028082F03AtanDown) := pow_two q11EdgeS004G028082F03AtanDown
  have hBridge8 : (q11EdgeS004G028082F03AtanDown ^ 2) = N3.frac (2027313615554351649001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082F03AtanDown ^ 2)) = N3.frac (-2027313615554351649001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2027313615554351649001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082F03AtanH1 = N3.frac (9598371794000404612862730754688175075986494094953263228714636778433564704252998704960975365233563) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b995d697bbb97501
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082F03AtanH2 = N3.frac (19040451080053451665386798728747676771706056021824854325318905613744204317) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ed5872d1eabfb258
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2027313615554351649001 : Int) * (19040451080053451665386798728747676771706056021824854325318905613744204317 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-38600965720888922942933583693983878568676699273041260694867350608090699171375651587935612937317 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G028082F03AtanDown ^ 2)) * q11EdgeS004G028082F03AtanH2) = N3.frac (-38600965720888922942933583693983878568676699273041260694867350608090699171375651587935612937317) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-38600965720888922942933583693983878568676699273041260694867350608090699171375651587935612937317 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9598371794000404612862730754688175075986494094953263228714636778433564704252998704960975365233563 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G028082F03AtanDown ^ 2)) * q11EdgeS004G028082F03AtanH2)) = N3.frac (9598371794000404612862730754688175075986494094953263228714636778433564704252998704960975365233563) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9598371794000404612862730754688175075986494094953263228714636778433564704252998704960975365233563 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9598371794000404612862730754688175075986494094953263228714636778433564704252998704960975365233563 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G028082F03AtanDown ^ 2)) * q11EdgeS004G028082F03AtanH2)) = q11EdgeS004G028082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082F03AtanDown ^ 2) 1 4 q11EdgeS004G028082F03AtanH2 q11EdgeS004G028082F03AtanH1 q11EdgeS004G028082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_076586d081b3a2e2 : q11EdgeS004G028082F03AtanH0 = N3.frac (8718329984287309841296105703447187573194314634518673098273619412691969179637516463640553650571667058407347014235878895597) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G028082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082F03AtanH0_exact : hsum (-q11EdgeS004G028082F03AtanDown ^ 2) 0 6 = q11EdgeS004G028082F03AtanH0 := by
  have hBridge1 : q11EdgeS004G028082F03AtanDown = N3.frac (-45025699501) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-45025699501 : Int) * (-45025699501 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2027313615554351649001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G028082F03AtanDown * q11EdgeS004G028082F03AtanDown) = N3.frac (2027313615554351649001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082F03AtanDown ^ 2) = (q11EdgeS004G028082F03AtanDown * q11EdgeS004G028082F03AtanDown) := pow_two q11EdgeS004G028082F03AtanDown
  have hBridge8 : (q11EdgeS004G028082F03AtanDown ^ 2) = N3.frac (2027313615554351649001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082F03AtanDown ^ 2)) = N3.frac (-2027313615554351649001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2027313615554351649001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082F03AtanH0 = N3.frac (8718329984287309841296105703447187573194314634518673098273619412691969179637516463640553650571667058407347014235878895597) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_076586d081b3a2e2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082F03AtanH1 = N3.frac (9598371794000404612862730754688175075986494094953263228714636778433564704252998704960975365233563) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b995d697bbb97501
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2027313615554351649001 : Int) * (9598371794000404612862730754688175075986494094953263228714636778433564704252998704960975365233563 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-19458909825129868818894229160660224220168346099744354810594132633562080409704961546674034111611834097930808894560620563 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G028082F03AtanDown ^ 2)) * q11EdgeS004G028082F03AtanH1) = N3.frac (-19458909825129868818894229160660224220168346099744354810594132633562080409704961546674034111611834097930808894560620563) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-19458909825129868818894229160660224220168346099744354810594132633562080409704961546674034111611834097930808894560620563 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8718329984287309841296105703447187573194314634518673098273619412691969179637516463640553650571667058407347014235878895597 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G028082F03AtanDown ^ 2)) * q11EdgeS004G028082F03AtanH1)) = N3.frac (8718329984287309841296105703447187573194314634518673098273619412691969179637516463640553650571667058407347014235878895597) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8718329984287309841296105703447187573194314634518673098273619412691969179637516463640553650571667058407347014235878895597 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8718329984287309841296105703447187573194314634518673098273619412691969179637516463640553650571667058407347014235878895597 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G028082F03AtanDown ^ 2)) * q11EdgeS004G028082F03AtanH1)) = q11EdgeS004G028082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082F03AtanDown ^ 2) 0 5 q11EdgeS004G028082F03AtanH1 q11EdgeS004G028082F03AtanH0 q11EdgeS004G028082F03AtanH1_exact hBridge33
theorem q11EdgeS004G028082F03AtanP0_exact : (q11EdgeS004G028082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G028082F03AtanP0 := by
  have hBridge1 : q11EdgeS004G028082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G028082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3533138385e3eca9 : q11EdgeS004G028082F03AtanP1 = N3.frac (2027313615554351649001) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G028082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082F03AtanP1_exact : (q11EdgeS004G028082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G028082F03AtanP1 := by
  have hBridge1 : q11EdgeS004G028082F03AtanP1 = N3.frac (2027313615554351649001) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3533138385e3eca9
  have hBridge2 : q11EdgeS004G028082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G028082F03AtanDown = N3.frac (-45025699501) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-45025699501 : Int) * (-45025699501 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2027313615554351649001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G028082F03AtanDown * q11EdgeS004G028082F03AtanDown) = N3.frac (2027313615554351649001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082F03AtanDown ^ 2) = (q11EdgeS004G028082F03AtanDown * q11EdgeS004G028082F03AtanDown) := pow_two q11EdgeS004G028082F03AtanDown
  have hBridge10 : (q11EdgeS004G028082F03AtanDown ^ 2) = N3.frac (2027313615554351649001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2027313615554351649001 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2027313615554351649001 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082F03AtanP0 * (q11EdgeS004G028082F03AtanDown ^ 2)) = N3.frac (2027313615554351649001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2027313615554351649001 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2027313615554351649001 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082F03AtanP0 * (q11EdgeS004G028082F03AtanDown ^ 2)) = q11EdgeS004G028082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082F03AtanDown ^ 2) 0 q11EdgeS004G028082F03AtanP0 q11EdgeS004G028082F03AtanP1 q11EdgeS004G028082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d0b37f16c08326be : q11EdgeS004G028082F03AtanP2 = N3.frac (4110000495812057516342162647980127904298001) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G028082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082F03AtanP2_exact : (q11EdgeS004G028082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G028082F03AtanP2 := by
  have hBridge1 : q11EdgeS004G028082F03AtanP2 = N3.frac (4110000495812057516342162647980127904298001) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d0b37f16c08326be
  have hBridge2 : q11EdgeS004G028082F03AtanP1 = N3.frac (2027313615554351649001) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3533138385e3eca9
  have hBridge3 : q11EdgeS004G028082F03AtanDown = N3.frac (-45025699501) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-45025699501 : Int) * (-45025699501 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2027313615554351649001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G028082F03AtanDown * q11EdgeS004G028082F03AtanDown) = N3.frac (2027313615554351649001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082F03AtanDown ^ 2) = (q11EdgeS004G028082F03AtanDown * q11EdgeS004G028082F03AtanDown) := pow_two q11EdgeS004G028082F03AtanDown
  have hBridge10 : (q11EdgeS004G028082F03AtanDown ^ 2) = N3.frac (2027313615554351649001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2027313615554351649001 : Int) * (2027313615554351649001 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (4110000495812057516342162647980127904298001 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082F03AtanP1 * (q11EdgeS004G028082F03AtanDown ^ 2)) = N3.frac (4110000495812057516342162647980127904298001) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4110000495812057516342162647980127904298001 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (4110000495812057516342162647980127904298001 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082F03AtanP1 * (q11EdgeS004G028082F03AtanDown ^ 2)) = q11EdgeS004G028082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082F03AtanDown ^ 2) 1 q11EdgeS004G028082F03AtanP1 q11EdgeS004G028082F03AtanP2 q11EdgeS004G028082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c7981637667f07f0 : q11EdgeS004G028082F03AtanP3 = N3.frac (8332259965094920236291893013557499919475087030210106169657947001) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G028082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082F03AtanP3_exact : (q11EdgeS004G028082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G028082F03AtanP3 := by
  have hBridge1 : q11EdgeS004G028082F03AtanP3 = N3.frac (8332259965094920236291893013557499919475087030210106169657947001) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c7981637667f07f0
  have hBridge2 : q11EdgeS004G028082F03AtanP2 = N3.frac (4110000495812057516342162647980127904298001) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d0b37f16c08326be
  have hBridge3 : q11EdgeS004G028082F03AtanDown = N3.frac (-45025699501) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-45025699501 : Int) * (-45025699501 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2027313615554351649001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G028082F03AtanDown * q11EdgeS004G028082F03AtanDown) = N3.frac (2027313615554351649001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082F03AtanDown ^ 2) = (q11EdgeS004G028082F03AtanDown * q11EdgeS004G028082F03AtanDown) := pow_two q11EdgeS004G028082F03AtanDown
  have hBridge10 : (q11EdgeS004G028082F03AtanDown ^ 2) = N3.frac (2027313615554351649001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4110000495812057516342162647980127904298001 : Int) * (2027313615554351649001 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (8332259965094920236291893013557499919475087030210106169657947001 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082F03AtanP2 * (q11EdgeS004G028082F03AtanDown ^ 2)) = N3.frac (8332259965094920236291893013557499919475087030210106169657947001) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8332259965094920236291893013557499919475087030210106169657947001 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (8332259965094920236291893013557499919475087030210106169657947001 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082F03AtanP2 * (q11EdgeS004G028082F03AtanDown ^ 2)) = q11EdgeS004G028082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082F03AtanDown ^ 2) 2 q11EdgeS004G028082F03AtanP2 q11EdgeS004G028082F03AtanP3 q11EdgeS004G028082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_20b2f2c2170ecd37 : q11EdgeS004G028082F03AtanP4 = N3.frac (16892104075575358613928955554985474629746718919346803757878016106720885407128612596001) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G028082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082F03AtanP4_exact : (q11EdgeS004G028082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G028082F03AtanP4 := by
  have hBridge1 : q11EdgeS004G028082F03AtanP4 = N3.frac (16892104075575358613928955554985474629746718919346803757878016106720885407128612596001) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_20b2f2c2170ecd37
  have hBridge2 : q11EdgeS004G028082F03AtanP3 = N3.frac (8332259965094920236291893013557499919475087030210106169657947001) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c7981637667f07f0
  have hBridge3 : q11EdgeS004G028082F03AtanDown = N3.frac (-45025699501) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-45025699501 : Int) * (-45025699501 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2027313615554351649001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G028082F03AtanDown * q11EdgeS004G028082F03AtanDown) = N3.frac (2027313615554351649001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082F03AtanDown ^ 2) = (q11EdgeS004G028082F03AtanDown * q11EdgeS004G028082F03AtanDown) := pow_two q11EdgeS004G028082F03AtanDown
  have hBridge10 : (q11EdgeS004G028082F03AtanDown ^ 2) = N3.frac (2027313615554351649001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8332259965094920236291893013557499919475087030210106169657947001 : Int) * (2027313615554351649001 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (16892104075575358613928955554985474629746718919346803757878016106720885407128612596001 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082F03AtanP3 * (q11EdgeS004G028082F03AtanDown ^ 2)) = N3.frac (16892104075575358613928955554985474629746718919346803757878016106720885407128612596001) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16892104075575358613928955554985474629746718919346803757878016106720885407128612596001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (16892104075575358613928955554985474629746718919346803757878016106720885407128612596001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082F03AtanP3 * (q11EdgeS004G028082F03AtanDown ^ 2)) = q11EdgeS004G028082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082F03AtanDown ^ 2) 3 q11EdgeS004G028082F03AtanP3 q11EdgeS004G028082F03AtanP4 q11EdgeS004G028082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1a260d11c7671578 : q11EdgeS004G028082F03AtanP5 = N3.frac (34245592587775079225917413014825380083490444254372605724988410947322965764093815196221825486697453768245001) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G028082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082F03AtanP5_exact : (q11EdgeS004G028082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G028082F03AtanP5 := by
  have hBridge1 : q11EdgeS004G028082F03AtanP5 = N3.frac (34245592587775079225917413014825380083490444254372605724988410947322965764093815196221825486697453768245001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1a260d11c7671578
  have hBridge2 : q11EdgeS004G028082F03AtanP4 = N3.frac (16892104075575358613928955554985474629746718919346803757878016106720885407128612596001) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_20b2f2c2170ecd37
  have hBridge3 : q11EdgeS004G028082F03AtanDown = N3.frac (-45025699501) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-45025699501 : Int) * (-45025699501 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2027313615554351649001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G028082F03AtanDown * q11EdgeS004G028082F03AtanDown) = N3.frac (2027313615554351649001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082F03AtanDown ^ 2) = (q11EdgeS004G028082F03AtanDown * q11EdgeS004G028082F03AtanDown) := pow_two q11EdgeS004G028082F03AtanDown
  have hBridge10 : (q11EdgeS004G028082F03AtanDown ^ 2) = N3.frac (2027313615554351649001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16892104075575358613928955554985474629746718919346803757878016106720885407128612596001 : Int) * (2027313615554351649001 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (34245592587775079225917413014825380083490444254372605724988410947322965764093815196221825486697453768245001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082F03AtanP4 * (q11EdgeS004G028082F03AtanDown ^ 2)) = N3.frac (34245592587775079225917413014825380083490444254372605724988410947322965764093815196221825486697453768245001) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34245592587775079225917413014825380083490444254372605724988410947322965764093815196221825486697453768245001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (34245592587775079225917413014825380083490444254372605724988410947322965764093815196221825486697453768245001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082F03AtanP4 * (q11EdgeS004G028082F03AtanDown ^ 2)) = q11EdgeS004G028082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082F03AtanDown ^ 2) 4 q11EdgeS004G028082F03AtanP4 q11EdgeS004G028082F03AtanP5 q11EdgeS004G028082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a55848e2d3a236ff : q11EdgeS004G028082F03AtanP6 = N3.frac (69426556125923601394455570273114426412618442668637617697533471119051435015989396302437677779826670753733328069003192594124894001) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G028082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082F03AtanP6_exact : (q11EdgeS004G028082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G028082F03AtanP6 := by
  have hBridge1 : q11EdgeS004G028082F03AtanP6 = N3.frac (69426556125923601394455570273114426412618442668637617697533471119051435015989396302437677779826670753733328069003192594124894001) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a55848e2d3a236ff
  have hBridge2 : q11EdgeS004G028082F03AtanP5 = N3.frac (34245592587775079225917413014825380083490444254372605724988410947322965764093815196221825486697453768245001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1a260d11c7671578
  have hBridge3 : q11EdgeS004G028082F03AtanDown = N3.frac (-45025699501) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-45025699501 : Int) * (-45025699501 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2027313615554351649001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G028082F03AtanDown * q11EdgeS004G028082F03AtanDown) = N3.frac (2027313615554351649001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082F03AtanDown ^ 2) = (q11EdgeS004G028082F03AtanDown * q11EdgeS004G028082F03AtanDown) := pow_two q11EdgeS004G028082F03AtanDown
  have hBridge10 : (q11EdgeS004G028082F03AtanDown ^ 2) = N3.frac (2027313615554351649001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (34245592587775079225917413014825380083490444254372605724988410947322965764093815196221825486697453768245001 : Int) * (2027313615554351649001 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (69426556125923601394455570273114426412618442668637617697533471119051435015989396302437677779826670753733328069003192594124894001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082F03AtanP5 * (q11EdgeS004G028082F03AtanDown ^ 2)) = N3.frac (69426556125923601394455570273114426412618442668637617697533471119051435015989396302437677779826670753733328069003192594124894001) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (69426556125923601394455570273114426412618442668637617697533471119051435015989396302437677779826670753733328069003192594124894001 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (69426556125923601394455570273114426412618442668637617697533471119051435015989396302437677779826670753733328069003192594124894001 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082F03AtanP5 * (q11EdgeS004G028082F03AtanDown ^ 2)) = q11EdgeS004G028082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082F03AtanDown ^ 2) 5 q11EdgeS004G028082F03AtanP5 q11EdgeS004G028082F03AtanP6 q11EdgeS004G028082F03AtanP5_exact hBridge19
def q11EdgeS004G028082F03AtanSeries : QI := ⟨((-1542328150846533402908765555083913634036985796352225734689189447659892274854337464702422110962580034395175103832218422426466688303120363548764035684620386949 : Rat) / (45045 * 2 ^ 507)), ((-1542328150829346314646832656290642784540562804546007939355112149778821799382921041954318644540714380492318542233449887803284740390743756085191362559861243259 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS004G028082F03AtanShifted : QI := ⟨((293855417305132538349029816845991770008661508426629656883532360748256894667459405000274996811925071011209554485682694944805096826788176947141256099183668587047976228689547 : Rat) / (4295825958251953125 * 2 ^ 507)), ((293855417306771626817550941500383761375364302411899126288691981983899995210733215084153647021140434191940764081727859523190501483019794776809003797296456979849482174130549 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G028082F03AtanPositive : QI := ⟨((2533460620102957002329539955455841636199029351632525502359718946565003465993453998369045321203943471018835215654338192040558182044779533275815968368061812568915766816609931 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2533460620104596090807060706570968595249737524639621095044395086414172558568116654868688763091567560110498853308783036352760828564202431830496545126300907573661070584637813 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G028082F03AtanValue : QI := ⟨((773801396777 : Rat) / 549755813888), ((386900698389 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_5e1f8a712f9bba88 : q11EdgeS004G028082F03AtanSeries.lo = N3.frac (-1542328150846533402908765555083913634036985796352225734689189447659892274854337464702422110962580034395175103832218422426466688303120363548764035684620386949) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G028082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8869eb83ef36ca6d : q11EdgeS004G028082F03AtanSeries.hi = N3.frac (-1542328150829346314646832656290642784540562804546007939355112149778821799382921041954318644540714380492318542233449887803284740390743756085191362559861243259) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G028082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082F03AtanSeries_exact : atser q11EdgeS004G028082F03AtanRatio = q11EdgeS004G028082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G028082F03AtanRatio q11EdgeS004G028082F03AtanDown q11EdgeS004G028082F03AtanUp q11EdgeS004G028082F03AtanH0 q11EdgeS004G028082F03AtanP6 q11EdgeS004G028082F03AtanSeries
    q11EdgeS004G028082F03AtanDown_exact q11EdgeS004G028082F03AtanUp_exact q11EdgeS004G028082F03AtanH0_exact q11EdgeS004G028082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082F03AtanDown = N3.frac (-45025699501) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G028082F03AtanUp = N3.frac (-90051399001) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G028082F03AtanH0 = N3.frac (8718329984287309841296105703447187573194314634518673098273619412691969179637516463640553650571667058407347014235878895597) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_076586d081b3a2e2
  have hBridge7 : q11EdgeS004G028082F03AtanP6 = N3.frac (69426556125923601394455570273114426412618442668637617697533471119051435015989396302437677779826670753733328069003192594124894001) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a55848e2d3a236ff
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-45025699501 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45025699500 rfl
  have hBridge11 : q11EdgeS004G028082F03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-45025699501 : Int) * (8718329984287309841296105703447187573194314634518673098273619412691969179637516463640553650571667058407347014235878895597 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-392548906023078464561878455764945287494228653415484416696120629551508709758312304397819761147908437836469822313614252285778273997097 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G028082F03AtanDown * q11EdgeS004G028082F03AtanH0) = N3.frac (-392548906023078464561878455764945287494228653415484416696120629551508709758312304397819761147908437836469822313614252285778273997097) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G028082F03AtanDown) = N3.frac (45025699501) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-45025699501) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (45025699501 : Int) * (69426556125923601394455570273114426412618442668637617697533471119051435015989396302437677779826670753733328069003192594124894001 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (3125979253515146792470461074612838663042535434168673891513661579495872109192767688115959393494740517222862003523586342352696135352503593501 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G028082F03AtanDown) * q11EdgeS004G028082F03AtanP6) = N3.frac (3125979253515146792470461074612838663042535434168673891513661579495872109192767688115959393494740517222862003523586342352696135352503593501) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3125979253515146792470461074612838663042535434168673891513661579495872109192767688115959393494740517222862003523586342352696135352503593501 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (3125979253515146792470461074612838663042535434168673891513661579495872109192767688115959393494740517222862003523586342352696135352503593501 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G028082F03AtanDown) * q11EdgeS004G028082F03AtanP6) / (13 : Rat)) = N3.frac (3125979253515146792470461074612838663042535434168673891513661579495872109192767688115959393494740517222862003523586342352696135352503593501) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-392548906023078464561878455764945287494228653415484416696120629551508709758312304397819761147908437836469822313614252285778273997097 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (3125979253515146792470461074612838663042535434168673891513661579495872109192767688115959393494740517222862003523586342352696135352503593501 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1542328150846533402908765555083913634036985796352225734689189447659892274854337464702422110962580034395175103832218422426466688303120363548764035684620386949 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G028082F03AtanDown * q11EdgeS004G028082F03AtanH0) - (((-q11EdgeS004G028082F03AtanDown) * q11EdgeS004G028082F03AtanP6) / (13 : Rat))) = N3.frac (-1542328150846533402908765555083913634036985796352225734689189447659892274854337464702422110962580034395175103832218422426466688303120363548764035684620386949) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-392548906023078464561878455764945287494228653415484416696120629551508709758312304397819761147908437836469822313614252285778273997097 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (3125979253515146792470461074612838663042535434168673891513661579495872109192767688115959393494740517222862003523586342352696135352503593501 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1542328150846511739872538695116641813741738729380290849918630658749824085179591558308705405082501390796578185280434067992782269849767859364546042834717425019 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G028082F03AtanDown * q11EdgeS004G028082F03AtanH0) + (((-q11EdgeS004G028082F03AtanDown) * q11EdgeS004G028082F03AtanP6) / (13 : Rat))) = N3.frac (-1542328150846511739872538695116641813741738729380290849918630658749824085179591558308705405082501390796578185280434067992782269849767859364546042834717425019) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-90051399001 : Int) * 549755813888 - (-45025699501 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS004G028082F03AtanUp - q11EdgeS004G028082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-1542328150846511739872538695116641813741738729380290849918630658749824085179591558308705405082501390796578185280434067992782269849767859364546042834717425019 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1542328150829346314646832656290642784540562804546007939355112149778821799382921041954318644540714380492318542233449887803284740390743756085191362559861243259 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G028082F03AtanDown * q11EdgeS004G028082F03AtanH0) + (((-q11EdgeS004G028082F03AtanDown) * q11EdgeS004G028082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G028082F03AtanUp - q11EdgeS004G028082F03AtanDown)) = N3.frac (-1542328150829346314646832656290642784540562804546007939355112149778821799382921041954318644540714380492318542233449887803284740390743756085191362559861243259) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G028082F03AtanSeries.lo = N3.frac (-1542328150846533402908765555083913634036985796352225734689189447659892274854337464702422110962580034395175103832218422426466688303120363548764035684620386949) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5e1f8a712f9bba88
  have hBridge53 : q11EdgeS004G028082F03AtanSeries.hi = N3.frac (-1542328150829346314646832656290642784540562804546007939355112149778821799382921041954318644540714380492318542233449887803284740390743756085191362559861243259) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8869eb83ef36ca6d
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-1542328150846533402908765555083913634036985796352225734689189447659892274854337464702422110962580034395175103832218422426466688303120363548764035684620386949 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-1542328150846533402908765555083913634036985796352225734689189447659892274854337464702422110962580034395175103832218422426466688303120363548764035684620386949 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G028082F03AtanDown * q11EdgeS004G028082F03AtanH0) - (((-q11EdgeS004G028082F03AtanDown) * q11EdgeS004G028082F03AtanP6) / (13 : Rat))) = q11EdgeS004G028082F03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-1542328150829346314646832656290642784540562804546007939355112149778821799382921041954318644540714380492318542233449887803284740390743756085191362559861243259 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-1542328150829346314646832656290642784540562804546007939355112149778821799382921041954318644540714380492318542233449887803284740390743756085191362559861243259 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G028082F03AtanDown * q11EdgeS004G028082F03AtanH0) + (((-q11EdgeS004G028082F03AtanDown) * q11EdgeS004G028082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G028082F03AtanUp - q11EdgeS004G028082F03AtanDown)) = q11EdgeS004G028082F03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_f30eecbd75a793af : q11EdgeS004G028082F03AtanShifted.lo = N3.frac (293855417305132538349029816845991770008661508426629656883532360748256894667459405000274996811925071011209554485682694944805096826788176947141256099183668587047976228689547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G028082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_25d357b98059f5be : q11EdgeS004G028082F03AtanShifted.hi = N3.frac (293855417306771626817550941500383761375364302411899126288691981983899995210733215084153647021140434191940764081727859523190501483019794776809003797296456979849482174130549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G028082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082F03AtanShifted_exact : atanS q11EdgeS004G028082F03AtanReduced = q11EdgeS004G028082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G028082F03AtanReduced q11EdgeS004G028082F03AtanRatio q11EdgeS004G028082F03AtanIndex q11EdgeS004G028082F03AtanSeries q11EdgeS004G028082F03AtanShifted
    q11EdgeS004G028082F03AtanIndex_exact q11EdgeS004G028082F03AtanRatio_exact q11EdgeS004G028082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G028082F03AtanSeries.lo = N3.frac (-1542328150846533402908765555083913634036985796352225734689189447659892274854337464702422110962580034395175103832218422426466688303120363548764035684620386949) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5e1f8a712f9bba88
  have hBridge9 : q11EdgeS004G028082F03AtanSeries.hi = N3.frac (-1542328150829346314646832656290642784540562804546007939355112149778821799382921041954318644540714380492318542233449887803284740390743756085191362559861243259) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8869eb83ef36ca6d
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-1542328150846533402908765555083913634036985796352225734689189447659892274854337464702422110962580034395175103832218422426466688303120363548764035684620386949 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (293855417305132538349029816845991770008661508426629656883532360748256894667459405000274996811925071011209554485682694944805096826788176947141256099183668587047976228689547 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G028082F03AtanSeries.lo) = N3.frac (293855417305132538349029816845991770008661508426629656883532360748256894667459405000274996811925071011209554485682694944805096826788176947141256099183668587047976228689547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-1542328150829346314646832656290642784540562804546007939355112149778821799382921041954318644540714380492318542233449887803284740390743756085191362559861243259 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (293855417306771626817550941500383761375364302411899126288691981983899995210733215084153647021140434191940764081727859523190501483019794776809003797296456979849482174130549 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G028082F03AtanSeries.hi) = N3.frac (293855417306771626817550941500383761375364302411899126288691981983899995210733215084153647021140434191940764081727859523190501483019794776809003797296456979849482174130549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G028082F03AtanShifted.lo = N3.frac (293855417305132538349029816845991770008661508426629656883532360748256894667459405000274996811925071011209554485682694944805096826788176947141256099183668587047976228689547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f30eecbd75a793af
  have hBridge21 : q11EdgeS004G028082F03AtanShifted.hi = N3.frac (293855417306771626817550941500383761375364302411899126288691981983899995210733215084153647021140434191940764081727859523190501483019794776809003797296456979849482174130549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_25d357b98059f5be
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (293855417305132538349029816845991770008661508426629656883532360748256894667459405000274996811925071011209554485682694944805096826788176947141256099183668587047976228689547 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (293855417305132538349029816845991770008661508426629656883532360748256894667459405000274996811925071011209554485682694944805096826788176947141256099183668587047976228689547 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G028082F03AtanSeries.lo) = q11EdgeS004G028082F03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (293855417306771626817550941500383761375364302411899126288691981983899995210733215084153647021140434191940764081727859523190501483019794776809003797296456979849482174130549 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (293855417306771626817550941500383761375364302411899126288691981983899995210733215084153647021140434191940764081727859523190501483019794776809003797296456979849482174130549 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G028082F03AtanSeries.hi) = q11EdgeS004G028082F03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G028082F03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_529ed3942839b909 : q11EdgeS004G028082F03AtanPositive.lo = N3.frac (2533460620102957002329539955455841636199029351632525502359718946565003465993453998369045321203943471018835215654338192040558182044779533275815968368061812568915766816609931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G028082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ad3189e08c4dd128 : q11EdgeS004G028082F03AtanPositive.hi = N3.frac (2533460620104596090807060706570968595249737524639621095044395086414172558568116654868688763091567560110498853308783036352760828564202431830496545126300907573661070584637813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G028082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082F03AtanPositive_exact : atanP q11EdgeS004G028082F03AtanMagnitude = q11EdgeS004G028082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G028082F03AtanMagnitude q11EdgeS004G028082F03AtanReduced q11EdgeS004G028082F03AtanShifted q11EdgeS004G028082F03AtanPositive
    q11EdgeS004G028082F03AtanReduced_exact q11EdgeS004G028082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082F03AtanMagnitude = N3.frac (33398936482430670829221) (5501670349150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5501670349150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5501670349149999999999 rfl
  have hInt7 : (1 : Int) * 5501670349150000000000 < (33398936482430670829221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27897266133280670829220 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G028082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G028082F03AtanShifted.lo = N3.frac (293855417305132538349029816845991770008661508426629656883532360748256894667459405000274996811925071011209554485682694944805096826788176947141256099183668587047976228689547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f30eecbd75a793af
  have hBridge24 : q11EdgeS004G028082F03AtanShifted.hi = N3.frac (293855417306771626817550941500383761375364302411899126288691981983899995210733215084153647021140434191940764081727859523190501483019794776809003797296456979849482174130549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_25d357b98059f5be
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (293855417306771626817550941500383761375364302411899126288691981983899995210733215084153647021140434191940764081727859523190501483019794776809003797296456979849482174130549 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2533460620102957002329539955455841636199029351632525502359718946565003465993453998369045321203943471018835215654338192040558182044779533275815968368061812568915766816609931 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G028082F03AtanShifted.hi) = N3.frac (2533460620102957002329539955455841636199029351632525502359718946565003465993453998369045321203943471018835215654338192040558182044779533275815968368061812568915766816609931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (293855417305132538349029816845991770008661508426629656883532360748256894667459405000274996811925071011209554485682694944805096826788176947141256099183668587047976228689547 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2533460620104596090807060706570968595249737524639621095044395086414172558568116654868688763091567560110498853308783036352760828564202431830496545126300907573661070584637813 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G028082F03AtanShifted.lo) = N3.frac (2533460620104596090807060706570968595249737524639621095044395086414172558568116654868688763091567560110498853308783036352760828564202431830496545126300907573661070584637813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G028082F03AtanPositive.lo = N3.frac (2533460620102957002329539955455841636199029351632525502359718946565003465993453998369045321203943471018835215654338192040558182044779533275815968368061812568915766816609931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_529ed3942839b909
  have hBridge46 : q11EdgeS004G028082F03AtanPositive.hi = N3.frac (2533460620104596090807060706570968595249737524639621095044395086414172558568116654868688763091567560110498853308783036352760828564202431830496545126300907573661070584637813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ad3189e08c4dd128
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2533460620102957002329539955455841636199029351632525502359718946565003465993453998369045321203943471018835215654338192040558182044779533275815968368061812568915766816609931 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2533460620102957002329539955455841636199029351632525502359718946565003465993453998369045321203943471018835215654338192040558182044779533275815968368061812568915766816609931 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G028082F03AtanShifted.hi) = q11EdgeS004G028082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2533460620104596090807060706570968595249737524639621095044395086414172558568116654868688763091567560110498853308783036352760828564202431830496545126300907573661070584637813 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2533460620104596090807060706570968595249737524639621095044395086414172558568116654868688763091567560110498853308783036352760828564202431830496545126300907573661070584637813 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G028082F03AtanShifted.lo) = q11EdgeS004G028082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G028082F03AtanValue_exact : atanI q11EdgeS004G028082F03AtanArgument = q11EdgeS004G028082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G028082F03AtanArgument q11EdgeS004G028082F03AtanMagnitude q11EdgeS004G028082F03AtanPositive q11EdgeS004G028082F03AtanValue
    q11EdgeS004G028082F03AtanMagnitude_exact q11EdgeS004G028082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082F03AtanArgument = N3.frac (33398936482430670829221) (5501670349150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5501670349150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5501670349149999999999 rfl
  have hInt7 : (0 : Int) * 5501670349150000000000 ≤ (33398936482430670829221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33398936482430670829221 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G028082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G028082F03AtanPositive.lo = N3.frac (2533460620102957002329539955455841636199029351632525502359718946565003465993453998369045321203943471018835215654338192040558182044779533275815968368061812568915766816609931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_529ed3942839b909
  have hBridge10 : q11EdgeS004G028082F03AtanPositive.hi = N3.frac (2533460620104596090807060706570968595249737524639621095044395086414172558568116654868688763091567560110498853308783036352760828564202431830496545126300907573661070584637813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ad3189e08c4dd128
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1547602793554 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2533460620102957002329539955455841636199029351632525502359718946565003465993453998369045321203943471018835215654338192040558182044779533275815968368061812568915766816609931 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 609826386562280764343704338518729368387166532062314536544575309105145673538859866569331747310462806392995389541266563662011809429466499053776454039286951962030907857043456 rfl
  have hInt13 : (2533460620102957002329539955455841636199029351632525502359718946565003465993453998369045321203943471018835215654338192040558182044779533275815968368061812568915766816609931 : Int) * 1099511627776 < ((1547602793554 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1190098905584712772457371465846495287516137190642883869733193974047812662142885315617153864369473140370452983096989581340554002595794823334983110478089048037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS004G028082F03AtanPositive.lo) = N3.frac (1547602793554) 1099511627776 := root129_rdn_cert (1547602793554 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1547602793556 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2533460620104596090807060706570968595249737524639621095044395086414172558568116654868688763091567560110498853308783036352760828564202431830496545126300907573661070584637813 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 612097934403013870954038456898543741062562720120856547214934123788359599860421837847670401994858368937644388223837433205257987389163871846997457590530342237953751030693887 rfl
  have hInt17 : (2533460620104596090807060706570968595249737524639621095044395086414172558568116654868688763091567560110498853308783036352760828564202431830496545126300907573661070584637813 : Int) * 1099511627776 ≤ (1547602793556 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1187827357743979665847037347466680914840741002584341859062835159364598735821323344338815209685077577825803984414418711797307824636097450541762106926845657762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS004G028082F03AtanPositive.hi) = N3.frac (1547602793556) 1099511627776 := root129_rup_cert (1547602793556 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G028082F03AtanValue.lo = N3.frac (773801396777) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G028082F03AtanValue.hi = N3.frac (386900698389) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1547602793554 : Int) * 549755813888 = (773801396777 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G028082F03AtanPositive.lo) = q11EdgeS004G028082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1547602793556 : Int) * 274877906944 = (386900698389 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G028082F03AtanPositive.hi) = q11EdgeS004G028082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G028082F03 : EV := ⟨⟨((5588619495007 : Rat) / 1099511627776), ((5588619495015 : Rat) / 1099511627776)⟩, ⟨((468597235759 : Rat) / 274877906944), ((1874388943037 : Rat) / 1099511627776)⟩, ⟨((773801396777 : Rat) / 549755813888), ((386900698389 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G028082F03AtU_exact : edge q11EdgeS004G028082F03U q11EdgeS004G028082Y = q11EdgeS004G028082F03 := by
  refine q11Edge082_exact q11EdgeS004G028082F03U q11EdgeS004G028082Y q11EdgeS004G028082F03LogArgument q11EdgeS004G028082F03AtanArgument q11EdgeS004G028082F03LogValue q11EdgeS004G028082F03AtanValue q11EdgeS004G028082F03
    q11EdgeS004G028082F03LogArgument_exact q11EdgeS004G028082F03AtanArgument_exact q11EdgeS004G028082F03LogValue_exact q11EdgeS004G028082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082F03U = N3.frac (33398936482430670829221) (6154378315848907645000) := rfl
  have hBridge5 : q11EdgeS004G028082Y = N3.frac (1100334069830000000) (1230875663169781529) := rfl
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
  have hInt17 : 0 < (6154378315848907645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6154378315848907644999 rfl
  have hInt18 : (0 : Int) * 6154378315848907645000 ≤ (33398936482430670829221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33398936482430670829221 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G028082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1230875663169781529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1230875663169781528 rfl
  have hInt22 : (0 : Int) * 1230875663169781529 ≤ (1100334069830000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1100334069830000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G028082F03LogValue.lo = N3.frac (468597235759) (137438953472) := rfl
  have hBridge25 : q11EdgeS004G028082F03LogValue.hi = N3.frac (1874388943037) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (468597235759 : Int) * (274877906944 : Int) = (468597235759 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082F03LogValue.lo) = N3.frac (468597235759) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1874388943037 : Int) * (1099511627776 : Int) = (1874388943037 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082F03LogValue.hi) = N3.frac (1874388943037) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G028082F03AtanValue.lo = N3.frac (773801396777) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G028082F03AtanValue.hi = N3.frac (386900698389) (274877906944) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((468597235759 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (193719328815 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082F03LogValue.lo) - (1 : Rat)) = N3.frac (193719328815) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (338340526000417495201272037376000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (33398936482430670829221 : Int) * (193719328815 : Int) * (338340526000417495201272037376000 : Int) = (1294003911702257318561378321860623 : Int) * 6154378315848907645000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS004G028082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082F03LogValue.lo) - (1 : Rat))) = N3.frac (1294003911702257318561378321860623) (338340526000417495201272037376000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1230875663169781529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (5286570718756523362519875584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1100334069830000000 : Int) * (773801396777 : Int) * (5286570718756523362519875584 : Int) = (6651875313716992616702421875 : Int) * 1230875663169781529 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G028082Y * q11EdgeS004G028082F03AtanValue.lo) = N3.frac (6651875313716992616702421875) (5286570718756523362519875584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (338340526000417495201272037376000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (5286570718756523362519875584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (338340526000417495201272037376000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1294003911702257318561378321860623 : Int) * 5286570718756523362519875584 + (6651875313716992616702421875 : Int) * 338340526000417495201272037376000) * (338340526000417495201272037376000 : Int) = (1719723931780144846030333321860623 : Int) * 338340526000417495201272037376000 * 5286570718756523362519875584 := rfl
  have hBridge57 : ((q11EdgeS004G028082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082F03AtanValue.lo)) = N3.frac (1719723931780144846030333321860623) (338340526000417495201272037376000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1874388943037 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (774877315261 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082F03LogValue.hi) - (1 : Rat)) = N3.frac (774877315261) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (6766810520008349904025440747520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (33398936482430670829221 : Int) * (774877315261 : Int) * (6766810520008349904025440747520000 : Int) = (25880078234078545307709997108041681 : Int) * 6154378315848907645000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G028082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082F03LogValue.hi) - (1 : Rat))) = N3.frac (25880078234078545307709997108041681) (6766810520008349904025440747520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1230875663169781529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2643285359378261681259937792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1100334069830000000 : Int) * (386900698389 : Int) * (2643285359378261681259937792 : Int) = (3325937656862794488311484375 : Int) * 1230875663169781529 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G028082Y * q11EdgeS004G028082F03AtanValue.hi) = N3.frac (3325937656862794488311484375) (2643285359378261681259937792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (6766810520008349904025440747520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2643285359378261681259937792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (6766810520008349904025440747520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((25880078234078545307709997108041681 : Int) * 2643285359378261681259937792 + (3325937656862794488311484375 : Int) * 6766810520008349904025440747520000) * (6766810520008349904025440747520000 : Int) = (34394478635647299197787397108041681 : Int) * 6766810520008349904025440747520000 * 2643285359378261681259937792 := rfl
  have hBridge77 : ((q11EdgeS004G028082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082F03AtanValue.hi)) = N3.frac (34394478635647299197787397108041681) (6766810520008349904025440747520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (338340526000417495201272037376000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5588619495007 : Int) * 338340526000417495201272037376000 ≤ (1719723931780144846030333321860623 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73861512967903246535770345832448 rfl
  have hInt80 : (1719723931780144846030333321860623 : Int) * 1099511627776 < ((5588619495007 : Int)+1) * 338340526000417495201272037376000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 264479013032514248665501691543551 rfl
  have hBridge81 : (rdn ((q11EdgeS004G028082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082F03AtanValue.lo))) = N3.frac (5588619495007) 1099511627776 := root129_rdn_cert (5588619495007 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (6766810520008349904025440747520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5588619495015 : Int)-1) * 6766810520008349904025440747520000 < (34394478635647299197787397108041681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2930376679245935627022543100051455 rfl
  have hInt84 : (34394478635647299197787397108041681 : Int) * 1099511627776 ≤ (5588619495015 : Int) * 6766810520008349904025440747520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3836433840762414277002897647468544 rfl
  have hBridge85 : (rup ((q11EdgeS004G028082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082F03AtanValue.hi))) = N3.frac (5588619495015) 1099511627776 := root129_rup_cert (5588619495015 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G028082F03.g.lo = N3.frac (5588619495007) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5588619495007 : Int) * 1099511627776 = (5588619495007 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G028082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082F03AtanValue.lo))) = q11EdgeS004G028082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G028082F03.g.hi = N3.frac (5588619495015) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5588619495015 : Int) * 1099511627776 = (5588619495015 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G028082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082F03AtanValue.hi))) = q11EdgeS004G028082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G028082F03.l.lo = N3.frac (468597235759) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (468597235759 : Int) * 274877906944 = (468597235759 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082F03LogValue.lo) = q11EdgeS004G028082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G028082F03.l.hi = N3.frac (1874388943037) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1874388943037 : Int) * 1099511627776 = (1874388943037 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082F03LogValue.hi) = q11EdgeS004G028082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G028082F03.a.lo = N3.frac (773801396777) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (773801396777 : Int) * 549755813888 = (773801396777 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G028082F03AtanValue.lo = q11EdgeS004G028082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G028082F03.a.hi = N3.frac (386900698389) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (386900698389 : Int) * 274877906944 = (386900698389 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G028082F03AtanValue.hi = q11EdgeS004G028082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G028082F03_exact : edge (q11EdgeS004G028082X + frequencyEdge 3) q11EdgeS004G028082Y = q11EdgeS004G028082F03 := by
  rw [q11EdgeS004G028082F03U_exact]
  exact q11EdgeS004G028082F03AtU_exact

end Li2Lean.P0.Q11Data
end
