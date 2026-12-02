/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G033.Coordinates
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
def q11EdgeS002G033082P05U : Rat := ((29060198014450651 : Rat) / 19218764272370000)
def q11EdgeS002G033082P05LogArgument : Rat := ((859026283630979227625118290886301 : Rat) / 369360900156925575545416900000000)
def q11EdgeS002G033082P05AtanArgument : Rat := ((29060198014450651 : Rat) / 3811977832031250)
theorem q11EdgeS002G033082P05U_exact : q11EdgeS002G033082X - pinnedEdge 5 = q11EdgeS002G033082P05U := by
  have hBridge1 : q11EdgeS002G033082X = N3.frac (45876616752774401) (19218764272370000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((45876616752774401 : Int) * 32 - (28 : Int) * 19218764272370000) * (19218764272370000 : Int) = (29060198014450651 : Int) * 19218764272370000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G033082X - pinnedEdge 5) = N3.frac (29060198014450651) (19218764272370000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G033082P05U = N3.frac (29060198014450651) (19218764272370000) := rfl
  have hInt9 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29060198014450651 : Int) * 19218764272370000 = (29060198014450651 : Int) * 19218764272370000 := rfl
  have hBridge12 : (q11EdgeS002G033082X - pinnedEdge 5) = q11EdgeS002G033082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G033082P05LogArgument_exact : q11EdgeS002G033082P05U ^ 2 + q11EdgeS002G033082Y ^ 2 = q11EdgeS002G033082P05LogArgument := by
  have hBridge1 : q11EdgeS002G033082P05U = N3.frac (29060198014450651) (19218764272370000) := rfl
  have hInt2 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29060198014450651 : Int) * (29060198014450651 : Int) * (369360900156925575545416900000000 : Int) = (844495108639081558786617314323801 : Int) * 19218764272370000 * 19218764272370000 := rfl
  have hBridge6 : (q11EdgeS002G033082P05U * q11EdgeS002G033082P05U) = N3.frac (844495108639081558786617314323801) (369360900156925575545416900000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P05U ^ 2) = (q11EdgeS002G033082P05U * q11EdgeS002G033082P05U) := pow_two q11EdgeS002G033082P05U
  have hBridge8 : (q11EdgeS002G033082P05U ^ 2) = N3.frac (844495108639081558786617314323801) (369360900156925575545416900000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082Y = N3.frac (3049582265625) (15375011417896) := rfl
  have hInt10 : (15375011417896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15375011417896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (236390976100432368349066816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3049582265625 : Int) * (3049582265625 : Int) * (236390976100432368349066816 : Int) = (9299951994814508056640625 : Int) * 15375011417896 * 15375011417896 := rfl
  have hBridge14 : (q11EdgeS002G033082Y * q11EdgeS002G033082Y) = N3.frac (9299951994814508056640625) (236390976100432368349066816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G033082Y ^ 2) = (q11EdgeS002G033082Y * q11EdgeS002G033082Y) := pow_two q11EdgeS002G033082Y
  have hBridge16 : (q11EdgeS002G033082Y ^ 2) = N3.frac (9299951994814508056640625) (236390976100432368349066816) := hBridge15.trans hBridge14
  have hInt17 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (236390976100432368349066816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((844495108639081558786617314323801 : Int) * 236390976100432368349066816 + (9299951994814508056640625 : Int) * 369360900156925575545416900000000) * (369360900156925575545416900000000 : Int) = (859026283630979227625118290886301 : Int) * 369360900156925575545416900000000 * 236390976100432368349066816 := rfl
  have hBridge21 : ((q11EdgeS002G033082P05U ^ 2) + (q11EdgeS002G033082Y ^ 2)) = N3.frac (859026283630979227625118290886301) (369360900156925575545416900000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G033082P05LogArgument = N3.frac (859026283630979227625118290886301) (369360900156925575545416900000000) := rfl
  have hInt23 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (859026283630979227625118290886301 : Int) * 369360900156925575545416900000000 = (859026283630979227625118290886301 : Int) * 369360900156925575545416900000000 := rfl
  have hBridge26 : ((q11EdgeS002G033082P05U ^ 2) + (q11EdgeS002G033082Y ^ 2)) = q11EdgeS002G033082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G033082P05AtanArgument_exact : q11EdgeS002G033082P05U / q11EdgeS002G033082Y = q11EdgeS002G033082P05AtanArgument := by
  have hBridge1 : q11EdgeS002G033082P05U = N3.frac (29060198014450651) (19218764272370000) := rfl
  have hBridge2 : q11EdgeS002G033082Y = N3.frac (3049582265625) (15375011417896) := rfl
  have hInt3 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15375011417896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3811977832031250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3049582265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29060198014450651 : Int) * 15375011417896 * (3811977832031250 : Int) = (29060198014450651 : Int) * 19218764272370000 * (3049582265625 : Int) := rfl
  have hBridge8 : (q11EdgeS002G033082P05U / q11EdgeS002G033082Y) = N3.frac (29060198014450651) (3811977832031250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G033082P05AtanArgument = N3.frac (29060198014450651) (3811977832031250) := rfl
  have hInt10 : (3811977832031250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3811977832031250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (29060198014450651 : Int) * 3811977832031250 = (29060198014450651 : Int) * 3811977832031250 := rfl
  have hBridge13 : (q11EdgeS002G033082P05U / q11EdgeS002G033082Y) = q11EdgeS002G033082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G033082P05LogK : Int := 1
def q11EdgeS002G033082P05LogDown : Rat := ((1278572511351 : Rat) / 1099511627776)
def q11EdgeS002G033082P05LogUp : Rat := ((159821563919 : Rat) / 137438953472)
def q11EdgeS002G033082P05LogY : Rat := ((179060883575 : Rat) / 2378084139127)
theorem q11EdgeS002G033082P05LogK_exact : logRed q11EdgeS002G033082P05LogArgument = q11EdgeS002G033082P05LogK := by
  have hBridge1 : q11EdgeS002G033082P05LogArgument = N3.frac (859026283630979227625118290886301) (369360900156925575545416900000000) := rfl
  have hInt2 : (369360900156925575545416900000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-166249791971916756700624910196299 : Int) * 859026283630979227625118290886301 + (386648778718548647382245925648174 : Int) * 369360900156925575545416900000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G033082P05LogArgument.num = (859026283630979227625118290886301 : Int) ∧ q11EdgeS002G033082P05LogArgument.den = (369360900156925575545416900000000 : Nat) := N3.canonical hInt2 (-166249791971916756700624910196299) (386648778718548647382245925648174) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 109 ≤ 859026283630979227625118290886301 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (859026283630979227625118290886301 : Nat) < 2 ^ (109 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 859026283630979227625118290886301 = 109 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 108 ≤ 369360900156925575545416900000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (369360900156925575545416900000000 : Nat) < 2 ^ (108 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 369360900156925575545416900000000 = 108 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (738721800313851151090833800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (859026283630979227625118290886301 : Int) * 1 * (738721800313851151090833800000000 : Int) = (859026283630979227625118290886301 : Int) * 369360900156925575545416900000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G033082P05LogArgument / pow2z (1 : Int)) = N3.frac (859026283630979227625118290886301) (738721800313851151090833800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (738721800313851151090833800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 738721800313851151090833799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (859026283630979227625118290886301 : Int) * 3 ≤ (4 : Int) * 738721800313851151090833800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 377808350362466921487980327341097 rfl
  have hBridge42 : (q11EdgeS002G033082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (738721800313851151090833800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 738721800313851151090833799999999 rfl
  have hInt45 : (2 : Int) * 738721800313851151090833800000000 ≤ (859026283630979227625118290886301 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1099635250265235380693687272658903 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G033082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (109 : Int) - 108 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G033082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G033082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 859026283630979227625118290886301 : Int) - (Nat.log2 369360900156925575545416900000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G033082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G033082P05LogDown_exact : rdn (q11EdgeS002G033082P05LogArgument / pow2z q11EdgeS002G033082P05LogK) = q11EdgeS002G033082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G033082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G033082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G033082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P05LogArgument = N3.frac (859026283630979227625118290886301) (369360900156925575545416900000000) := rfl
  have hInt10 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (738721800313851151090833800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (859026283630979227625118290886301 : Int) * 1 * (738721800313851151090833800000000 : Int) = (859026283630979227625118290886301 : Int) * 369360900156925575545416900000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082P05LogArgument / pow2z q11EdgeS002G033082P05LogK) = N3.frac (859026283630979227625118290886301) (738721800313851151090833800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (738721800313851151090833800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1278572511351 : Int) * 738721800313851151090833800000000 ≤ (859026283630979227625118290886301 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 453228026327523934393414449496576 rfl
  have hInt18 : (859026283630979227625118290886301 : Int) * 1099511627776 < ((1278572511351 : Int)+1) * 738721800313851151090833800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 285493773986327216697419350503423 rfl
  have hBridge19 : (rdn (q11EdgeS002G033082P05LogArgument / pow2z q11EdgeS002G033082P05LogK)) = N3.frac (1278572511351) 1099511627776 := root129_rdn_cert (1278572511351 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G033082P05LogDown = N3.frac (1278572511351) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1278572511351 : Int) * 1099511627776 = (1278572511351 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G033082P05LogArgument / pow2z q11EdgeS002G033082P05LogK)) = q11EdgeS002G033082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G033082P05LogUp_exact : rup (q11EdgeS002G033082P05LogArgument / pow2z q11EdgeS002G033082P05LogK) = q11EdgeS002G033082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G033082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G033082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G033082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P05LogArgument = N3.frac (859026283630979227625118290886301) (369360900156925575545416900000000) := rfl
  have hInt10 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (738721800313851151090833800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (859026283630979227625118290886301 : Int) * 1 * (738721800313851151090833800000000 : Int) = (859026283630979227625118290886301 : Int) * 369360900156925575545416900000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082P05LogArgument / pow2z q11EdgeS002G033082P05LogK) = N3.frac (859026283630979227625118290886301) (738721800313851151090833800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (738721800313851151090833800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1278572511352 : Int)-1) * 738721800313851151090833800000000 < (859026283630979227625118290886301 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 453228026327523934393414449496575 rfl
  have hInt18 : (859026283630979227625118290886301 : Int) * 1099511627776 ≤ (1278572511352 : Int) * 738721800313851151090833800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 285493773986327216697419350503424 rfl
  have hBridge19 : (rup (q11EdgeS002G033082P05LogArgument / pow2z q11EdgeS002G033082P05LogK)) = N3.frac (1278572511352) 1099511627776 := root129_rup_cert (1278572511352 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G033082P05LogUp = N3.frac (159821563919) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1278572511352 : Int) * 137438953472 = (159821563919 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G033082P05LogArgument / pow2z q11EdgeS002G033082P05LogK)) = q11EdgeS002G033082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G033082P05LogY_exact : logCoordinate q11EdgeS002G033082P05LogDown = q11EdgeS002G033082P05LogY := by
  have hBridge1 : q11EdgeS002G033082P05LogDown = N3.frac (1278572511351) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1278572511351 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (179060883575 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G033082P05LogDown - (1 : Rat)) = N3.frac (179060883575) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1278572511351 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2378084139127 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G033082P05LogDown + (1 : Rat)) = N3.frac (2378084139127) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2378084139127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2378084139127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (179060883575 : Int) * 1099511627776 * (2378084139127 : Int) = (179060883575 : Int) * 1099511627776 * (2378084139127 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G033082P05LogDown - (1 : Rat)) / (q11EdgeS002G033082P05LogDown + (1 : Rat))) = N3.frac (179060883575) (2378084139127) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G033082P05LogDown = ((q11EdgeS002G033082P05LogDown - (1 : Rat)) / (q11EdgeS002G033082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G033082P05LogDown = N3.frac (179060883575) (2378084139127) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G033082P05LogY = N3.frac (179060883575) (2378084139127) := rfl
  have hInt23 : (2378084139127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2378084139127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (179060883575 : Int) * 2378084139127 = (179060883575 : Int) * 2378084139127 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G033082P05LogDown = q11EdgeS002G033082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G033082P05LogH0 : Rat := ((573759817852437238800390179990547100829480925253251969851265210472061234558488835531858626993407479680579325600314867845563876 : Rat) / 572673857559375916315946133114500711786065285193689746585931792258139686098624474721644179743556341907403024149598165564703251)
def q11EdgeS002G033082P05LogH1 : Rat := ((33869789667725959395954498236761800887260886239777244962550198870914493554333907492120801305435219073 : Rat) / 101263498007234327319359673556044944444660889373437208739941100606243686223653225576769170469807133219)
def q11EdgeS002G033082P05LogH2 : Rat := ((17978830901437422497097431488743467271191316766060966039211040825106677394336 : Rat) / 89529981972312797923133244275740572978361378184608593454126402799228169581055)
def q11EdgeS002G033082P05LogH3 : Rat := ((3180268400764220865662735775344995847766769557978959 : Rat) / 22163691678804181601591016961358501450980476043200213)
def q11EdgeS002G033082P05LogH4 : Rat := ((62496691100681388958569044 : Rat) / 559873133103973064539890771)
def q11EdgeS002G033082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G033082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G033082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G033082P05LogP1 : Rat := ((32062800026659704780625 : Rat) / 5655284172767404692322129)
def q11EdgeS002G033082P05LogP2 : Rat := ((1028023145549569565591186358990079479375390625 : Rat) / 31982239074753508804604642079882397476162303092641)
def q11EdgeS002G033082P05LogP3 : Rat := ((32961300538533532635638099931729475810450383874502812534289306640625 : Rat) / 180868650449116763481077261163112268643154299362845643341669500604501352689)
def q11EdgeS002G033082P05LogP4 : Rat := ((1056831587785631491732697077524246346012628360479498173037860222322432049983886871337890625 : Rat) / 1022863616234690174943027005616615600451120094681183926666071723295390769935891167442112833028354881)
def q11EdgeS002G033082P05LogP5 : Rat := ((33884979861027963526331229095075140185231817146525110230975037997318069980393235041464667309275936985015869140625 : Rat) / 5784584419791675922383294273883845573596619042360502490766987800587269556551762370925698785288447898054576001511092581461649)
def q11EdgeS002G033082P05LogP6 : Rat := ((1086447333191530948544481979579316006104257514245422027918777775631740132619493792672461163256197373530295661728735065519809722900390625 : Rat) / 32713468715284785608089356784256985460249825140308553313222223911167097251590350661383255667781274144307693167887531686949318264570456402830767530721)
theorem q11EdgeS002G033082P05LogH6_exact : hsum (q11EdgeS002G033082P05LogY ^ 2) 6 0 = q11EdgeS002G033082P05LogH6 := by
  have hBridge1 : q11EdgeS002G033082P05LogY = N3.frac (179060883575) (2378084139127) := rfl
  have hInt2 : (2378084139127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2378084139127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5655284172767404692322129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (179060883575 : Int) * (179060883575 : Int) * (5655284172767404692322129 : Int) = (32062800026659704780625 : Int) * 2378084139127 * 2378084139127 := rfl
  have hBridge6 : (q11EdgeS002G033082P05LogY * q11EdgeS002G033082P05LogY) = N3.frac (32062800026659704780625) (5655284172767404692322129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P05LogY ^ 2) = (q11EdgeS002G033082P05LogY * q11EdgeS002G033082P05LogY) := pow_two q11EdgeS002G033082P05LogY
  have hBridge8 : (q11EdgeS002G033082P05LogY ^ 2) = N3.frac (32062800026659704780625) (5655284172767404692322129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G033082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G033082P05LogH5_exact : hsum (q11EdgeS002G033082P05LogY ^ 2) 5 1 = q11EdgeS002G033082P05LogH5 := by
  have hBridge1 : q11EdgeS002G033082P05LogY = N3.frac (179060883575) (2378084139127) := rfl
  have hInt2 : (2378084139127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2378084139127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5655284172767404692322129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (179060883575 : Int) * (179060883575 : Int) * (5655284172767404692322129 : Int) = (32062800026659704780625 : Int) * 2378084139127 * 2378084139127 := rfl
  have hBridge6 : (q11EdgeS002G033082P05LogY * q11EdgeS002G033082P05LogY) = N3.frac (32062800026659704780625) (5655284172767404692322129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P05LogY ^ 2) = (q11EdgeS002G033082P05LogY * q11EdgeS002G033082P05LogY) := pow_two q11EdgeS002G033082P05LogY
  have hBridge8 : (q11EdgeS002G033082P05LogY ^ 2) = N3.frac (32062800026659704780625) (5655284172767404692322129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5655284172767404692322129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32062800026659704780625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5655284172767404692322129 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G033082P05LogY ^ 2) * q11EdgeS002G033082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G033082P05LogY ^ 2) * q11EdgeS002G033082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G033082P05LogY ^ 2) * q11EdgeS002G033082P05LogH6)) = q11EdgeS002G033082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082P05LogY ^ 2) 5 0 q11EdgeS002G033082P05LogH6 q11EdgeS002G033082P05LogH5 q11EdgeS002G033082P05LogH6_exact hBridge32
theorem q11EdgeS002G033082P05LogH4_exact : hsum (q11EdgeS002G033082P05LogY ^ 2) 4 2 = q11EdgeS002G033082P05LogH4 := by
  have hBridge1 : q11EdgeS002G033082P05LogY = N3.frac (179060883575) (2378084139127) := rfl
  have hInt2 : (2378084139127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2378084139127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5655284172767404692322129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (179060883575 : Int) * (179060883575 : Int) * (5655284172767404692322129 : Int) = (32062800026659704780625 : Int) * 2378084139127 * 2378084139127 := rfl
  have hBridge6 : (q11EdgeS002G033082P05LogY * q11EdgeS002G033082P05LogY) = N3.frac (32062800026659704780625) (5655284172767404692322129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P05LogY ^ 2) = (q11EdgeS002G033082P05LogY * q11EdgeS002G033082P05LogY) := pow_two q11EdgeS002G033082P05LogY
  have hBridge8 : (q11EdgeS002G033082P05LogY ^ 2) = N3.frac (32062800026659704780625) (5655284172767404692322129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P05LogH4 = N3.frac (62496691100681388958569044) (559873133103973064539890771) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5655284172767404692322129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62208125900441451615543419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32062800026659704780625 : Int) * (1 : Int) * (62208125900441451615543419 : Int) = (32062800026659704780625 : Int) * 5655284172767404692322129 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G033082P05LogY ^ 2) * q11EdgeS002G033082P05LogH5) = N3.frac (32062800026659704780625) (62208125900441451615543419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62208125900441451615543419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (559873133103973064539890771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62208125900441451615543419 + (32062800026659704780625 : Int) * 9) * (559873133103973064539890771 : Int) = (62496691100681388958569044 : Int) * 9 * 62208125900441451615543419 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G033082P05LogY ^ 2) * q11EdgeS002G033082P05LogH5)) = N3.frac (62496691100681388958569044) (559873133103973064539890771) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (559873133103973064539890771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (559873133103973064539890771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62496691100681388958569044 : Int) * 559873133103973064539890771 = (62496691100681388958569044 : Int) * 559873133103973064539890771 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G033082P05LogY ^ 2) * q11EdgeS002G033082P05LogH5)) = q11EdgeS002G033082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082P05LogY ^ 2) 4 1 q11EdgeS002G033082P05LogH5 q11EdgeS002G033082P05LogH4 q11EdgeS002G033082P05LogH5_exact hBridge32
theorem q11EdgeS002G033082P05LogH3_exact : hsum (q11EdgeS002G033082P05LogY ^ 2) 3 3 = q11EdgeS002G033082P05LogH3 := by
  have hBridge1 : q11EdgeS002G033082P05LogY = N3.frac (179060883575) (2378084139127) := rfl
  have hInt2 : (2378084139127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2378084139127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5655284172767404692322129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (179060883575 : Int) * (179060883575 : Int) * (5655284172767404692322129 : Int) = (32062800026659704780625 : Int) * 2378084139127 * 2378084139127 := rfl
  have hBridge6 : (q11EdgeS002G033082P05LogY * q11EdgeS002G033082P05LogY) = N3.frac (32062800026659704780625) (5655284172767404692322129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P05LogY ^ 2) = (q11EdgeS002G033082P05LogY * q11EdgeS002G033082P05LogY) := pow_two q11EdgeS002G033082P05LogY
  have hBridge8 : (q11EdgeS002G033082P05LogY ^ 2) = N3.frac (32062800026659704780625) (5655284172767404692322129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P05LogH3 = N3.frac (3180268400764220865662735775344995847766769557978959) (22163691678804181601591016961358501450980476043200213) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082P05LogH4 = N3.frac (62496691100681388958569044) (559873133103973064539890771) := rfl
  have hInt19 : (5655284172767404692322129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (559873133103973064539890771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3166241668400597371655859565908357350140068006171459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32062800026659704780625 : Int) * (62496691100681388958569044 : Int) * (3166241668400597371655859565908357350140068006171459 : Int) = (2003818909089070572410887062376928232385935972500 : Int) * 5655284172767404692322129 * 559873133103973064539890771 := rfl
  have hBridge23 : ((q11EdgeS002G033082P05LogY ^ 2) * q11EdgeS002G033082P05LogH4) = N3.frac (2003818909089070572410887062376928232385935972500) (3166241668400597371655859565908357350140068006171459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3166241668400597371655859565908357350140068006171459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22163691678804181601591016961358501450980476043200213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3166241668400597371655859565908357350140068006171459 + (2003818909089070572410887062376928232385935972500 : Int) * 7) * (22163691678804181601591016961358501450980476043200213 : Int) = (3180268400764220865662735775344995847766769557978959 : Int) * 7 * 3166241668400597371655859565908357350140068006171459 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G033082P05LogY ^ 2) * q11EdgeS002G033082P05LogH4)) = N3.frac (3180268400764220865662735775344995847766769557978959) (22163691678804181601591016961358501450980476043200213) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22163691678804181601591016961358501450980476043200213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22163691678804181601591016961358501450980476043200213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3180268400764220865662735775344995847766769557978959 : Int) * 22163691678804181601591016961358501450980476043200213 = (3180268400764220865662735775344995847766769557978959 : Int) * 22163691678804181601591016961358501450980476043200213 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G033082P05LogY ^ 2) * q11EdgeS002G033082P05LogH4)) = q11EdgeS002G033082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082P05LogY ^ 2) 3 2 q11EdgeS002G033082P05LogH4 q11EdgeS002G033082P05LogH3 q11EdgeS002G033082P05LogH4_exact hBridge32
theorem q11EdgeS002G033082P05LogH2_exact : hsum (q11EdgeS002G033082P05LogY ^ 2) 2 4 = q11EdgeS002G033082P05LogH2 := by
  have hBridge1 : q11EdgeS002G033082P05LogY = N3.frac (179060883575) (2378084139127) := rfl
  have hInt2 : (2378084139127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2378084139127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5655284172767404692322129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (179060883575 : Int) * (179060883575 : Int) * (5655284172767404692322129 : Int) = (32062800026659704780625 : Int) * 2378084139127 * 2378084139127 := rfl
  have hBridge6 : (q11EdgeS002G033082P05LogY * q11EdgeS002G033082P05LogY) = N3.frac (32062800026659704780625) (5655284172767404692322129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P05LogY ^ 2) = (q11EdgeS002G033082P05LogY * q11EdgeS002G033082P05LogY) := pow_two q11EdgeS002G033082P05LogY
  have hBridge8 : (q11EdgeS002G033082P05LogY ^ 2) = N3.frac (32062800026659704780625) (5655284172767404692322129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P05LogH2 = N3.frac (17978830901437422497097431488743467271191316766060966039211040825106677394336) (89529981972312797923133244275740572978361378184608593454126402799228169581055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082P05LogH3 = N3.frac (3180268400764220865662735775344995847766769557978959) (22163691678804181601591016961358501450980476043200213) := rfl
  have hInt19 : (5655284172767404692322129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22163691678804181601591016961358501450980476043200213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17905996394462559584626648855148114595672275636921718690825280559845633916211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32062800026659704780625 : Int) * (3180268400764220865662735775344995847766769557978959 : Int) * (17905996394462559584626648855148114595672275636921718690825280559845633916211 : Int) = (14566901394972582494156526719070535103808225827849469677152053052208695625 : Int) * 5655284172767404692322129 * 22163691678804181601591016961358501450980476043200213 := rfl
  have hBridge23 : ((q11EdgeS002G033082P05LogY ^ 2) * q11EdgeS002G033082P05LogH3) = N3.frac (14566901394972582494156526719070535103808225827849469677152053052208695625) (17905996394462559584626648855148114595672275636921718690825280559845633916211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17905996394462559584626648855148114595672275636921718690825280559845633916211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (89529981972312797923133244275740572978361378184608593454126402799228169581055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17905996394462559584626648855148114595672275636921718690825280559845633916211 + (14566901394972582494156526719070535103808225827849469677152053052208695625 : Int) * 5) * (89529981972312797923133244275740572978361378184608593454126402799228169581055 : Int) = (17978830901437422497097431488743467271191316766060966039211040825106677394336 : Int) * 5 * 17905996394462559584626648855148114595672275636921718690825280559845633916211 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G033082P05LogY ^ 2) * q11EdgeS002G033082P05LogH3)) = N3.frac (17978830901437422497097431488743467271191316766060966039211040825106677394336) (89529981972312797923133244275740572978361378184608593454126402799228169581055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (89529981972312797923133244275740572978361378184608593454126402799228169581055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (89529981972312797923133244275740572978361378184608593454126402799228169581055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17978830901437422497097431488743467271191316766060966039211040825106677394336 : Int) * 89529981972312797923133244275740572978361378184608593454126402799228169581055 = (17978830901437422497097431488743467271191316766060966039211040825106677394336 : Int) * 89529981972312797923133244275740572978361378184608593454126402799228169581055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G033082P05LogY ^ 2) * q11EdgeS002G033082P05LogH3)) = q11EdgeS002G033082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082P05LogY ^ 2) 2 3 q11EdgeS002G033082P05LogH3 q11EdgeS002G033082P05LogH2 q11EdgeS002G033082P05LogH3_exact hBridge32
theorem q11EdgeS002G033082P05LogH1_exact : hsum (q11EdgeS002G033082P05LogY ^ 2) 1 5 = q11EdgeS002G033082P05LogH1 := by
  have hBridge1 : q11EdgeS002G033082P05LogY = N3.frac (179060883575) (2378084139127) := rfl
  have hInt2 : (2378084139127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2378084139127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5655284172767404692322129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (179060883575 : Int) * (179060883575 : Int) * (5655284172767404692322129 : Int) = (32062800026659704780625 : Int) * 2378084139127 * 2378084139127 := rfl
  have hBridge6 : (q11EdgeS002G033082P05LogY * q11EdgeS002G033082P05LogY) = N3.frac (32062800026659704780625) (5655284172767404692322129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P05LogY ^ 2) = (q11EdgeS002G033082P05LogY * q11EdgeS002G033082P05LogY) := pow_two q11EdgeS002G033082P05LogY
  have hBridge8 : (q11EdgeS002G033082P05LogY ^ 2) = N3.frac (32062800026659704780625) (5655284172767404692322129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P05LogH1 = N3.frac (33869789667725959395954498236761800887260886239777244962550198870914493554333907492120801305435219073) (101263498007234327319359673556044944444660889373437208739941100606243686223653225576769170469807133219) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082P05LogH2 = N3.frac (17978830901437422497097431488743467271191316766060966039211040825106677394336) (89529981972312797923133244275740572978361378184608593454126402799228169581055) := rfl
  have hInt19 : (5655284172767404692322129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (89529981972312797923133244275740572978361378184608593454126402799228169581055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (101263498007234327319359673556044944444660889373437208739941100606243686223653225576769170469807133219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32062800026659704780625 : Int) * (17978830901437422497097431488743467271191316766060966039211040825106677394336 : Int) * (101263498007234327319359673556044944444660889373437208739941100606243686223653225576769170469807133219 : Int) = (115290331981183622834607051413486072373923115298175382569832002166598146449498966531077815499508000 : Int) * 5655284172767404692322129 * 89529981972312797923133244275740572978361378184608593454126402799228169581055 := rfl
  have hBridge23 : ((q11EdgeS002G033082P05LogY ^ 2) * q11EdgeS002G033082P05LogH2) = N3.frac (115290331981183622834607051413486072373923115298175382569832002166598146449498966531077815499508000) (101263498007234327319359673556044944444660889373437208739941100606243686223653225576769170469807133219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (101263498007234327319359673556044944444660889373437208739941100606243686223653225576769170469807133219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (101263498007234327319359673556044944444660889373437208739941100606243686223653225576769170469807133219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 101263498007234327319359673556044944444660889373437208739941100606243686223653225576769170469807133219 + (115290331981183622834607051413486072373923115298175382569832002166598146449498966531077815499508000 : Int) * 3) * (101263498007234327319359673556044944444660889373437208739941100606243686223653225576769170469807133219 : Int) = (33869789667725959395954498236761800887260886239777244962550198870914493554333907492120801305435219073 : Int) * 3 * 101263498007234327319359673556044944444660889373437208739941100606243686223653225576769170469807133219 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G033082P05LogY ^ 2) * q11EdgeS002G033082P05LogH2)) = N3.frac (33869789667725959395954498236761800887260886239777244962550198870914493554333907492120801305435219073) (101263498007234327319359673556044944444660889373437208739941100606243686223653225576769170469807133219) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (101263498007234327319359673556044944444660889373437208739941100606243686223653225576769170469807133219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (101263498007234327319359673556044944444660889373437208739941100606243686223653225576769170469807133219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33869789667725959395954498236761800887260886239777244962550198870914493554333907492120801305435219073 : Int) * 101263498007234327319359673556044944444660889373437208739941100606243686223653225576769170469807133219 = (33869789667725959395954498236761800887260886239777244962550198870914493554333907492120801305435219073 : Int) * 101263498007234327319359673556044944444660889373437208739941100606243686223653225576769170469807133219 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G033082P05LogY ^ 2) * q11EdgeS002G033082P05LogH2)) = q11EdgeS002G033082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082P05LogY ^ 2) 1 4 q11EdgeS002G033082P05LogH2 q11EdgeS002G033082P05LogH1 q11EdgeS002G033082P05LogH2_exact hBridge32
theorem q11EdgeS002G033082P05LogH0_exact : hsum (q11EdgeS002G033082P05LogY ^ 2) 0 6 = q11EdgeS002G033082P05LogH0 := by
  have hBridge1 : q11EdgeS002G033082P05LogY = N3.frac (179060883575) (2378084139127) := rfl
  have hInt2 : (2378084139127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2378084139127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5655284172767404692322129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (179060883575 : Int) * (179060883575 : Int) * (5655284172767404692322129 : Int) = (32062800026659704780625 : Int) * 2378084139127 * 2378084139127 := rfl
  have hBridge6 : (q11EdgeS002G033082P05LogY * q11EdgeS002G033082P05LogY) = N3.frac (32062800026659704780625) (5655284172767404692322129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P05LogY ^ 2) = (q11EdgeS002G033082P05LogY * q11EdgeS002G033082P05LogY) := pow_two q11EdgeS002G033082P05LogY
  have hBridge8 : (q11EdgeS002G033082P05LogY ^ 2) = N3.frac (32062800026659704780625) (5655284172767404692322129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P05LogH0 = N3.frac (573759817852437238800390179990547100829480925253251969851265210472061234558488835531858626993407479680579325600314867845563876) (572673857559375916315946133114500711786065285193689746585931792258139686098624474721644179743556341907403024149598165564703251) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082P05LogH1 = N3.frac (33869789667725959395954498236761800887260886239777244962550198870914493554333907492120801305435219073) (101263498007234327319359673556044944444660889373437208739941100606243686223653225576769170469807133219) := rfl
  have hInt19 : (5655284172767404692322129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (101263498007234327319359673556044944444660889373437208739941100606243686223653225576769170469807133219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (572673857559375916315946133114500711786065285193689746585931792258139686098624474721644179743556341907403024149598165564703251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32062800026659704780625 : Int) * (33869789667725959395954498236761800887260886239777244962550198870914493554333907492120801305435219073 : Int) * (572673857559375916315946133114500711786065285193689746585931792258139686098624474721644179743556341907403024149598165564703251 : Int) = (1085960293061322484444046876046389043415640059562223265333418213921548459864360810214447249851137773176301450716702280860625 : Int) * 5655284172767404692322129 * 101263498007234327319359673556044944444660889373437208739941100606243686223653225576769170469807133219 := rfl
  have hBridge23 : ((q11EdgeS002G033082P05LogY ^ 2) * q11EdgeS002G033082P05LogH1) = N3.frac (1085960293061322484444046876046389043415640059562223265333418213921548459864360810214447249851137773176301450716702280860625) (572673857559375916315946133114500711786065285193689746585931792258139686098624474721644179743556341907403024149598165564703251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (572673857559375916315946133114500711786065285193689746585931792258139686098624474721644179743556341907403024149598165564703251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (572673857559375916315946133114500711786065285193689746585931792258139686098624474721644179743556341907403024149598165564703251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 572673857559375916315946133114500711786065285193689746585931792258139686098624474721644179743556341907403024149598165564703251 + (1085960293061322484444046876046389043415640059562223265333418213921548459864360810214447249851137773176301450716702280860625 : Int) * 1) * (572673857559375916315946133114500711786065285193689746585931792258139686098624474721644179743556341907403024149598165564703251 : Int) = (573759817852437238800390179990547100829480925253251969851265210472061234558488835531858626993407479680579325600314867845563876 : Int) * 1 * 572673857559375916315946133114500711786065285193689746585931792258139686098624474721644179743556341907403024149598165564703251 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G033082P05LogY ^ 2) * q11EdgeS002G033082P05LogH1)) = N3.frac (573759817852437238800390179990547100829480925253251969851265210472061234558488835531858626993407479680579325600314867845563876) (572673857559375916315946133114500711786065285193689746585931792258139686098624474721644179743556341907403024149598165564703251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (572673857559375916315946133114500711786065285193689746585931792258139686098624474721644179743556341907403024149598165564703251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (572673857559375916315946133114500711786065285193689746585931792258139686098624474721644179743556341907403024149598165564703251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (573759817852437238800390179990547100829480925253251969851265210472061234558488835531858626993407479680579325600314867845563876 : Int) * 572673857559375916315946133114500711786065285193689746585931792258139686098624474721644179743556341907403024149598165564703251 = (573759817852437238800390179990547100829480925253251969851265210472061234558488835531858626993407479680579325600314867845563876 : Int) * 572673857559375916315946133114500711786065285193689746585931792258139686098624474721644179743556341907403024149598165564703251 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G033082P05LogY ^ 2) * q11EdgeS002G033082P05LogH1)) = q11EdgeS002G033082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082P05LogY ^ 2) 0 5 q11EdgeS002G033082P05LogH1 q11EdgeS002G033082P05LogH0 q11EdgeS002G033082P05LogH1_exact hBridge32
theorem q11EdgeS002G033082P05LogP0_exact : (q11EdgeS002G033082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G033082P05LogP0 := by
  have hBridge1 : q11EdgeS002G033082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G033082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G033082P05LogP1_exact : (q11EdgeS002G033082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G033082P05LogP1 := by
  have hBridge1 : q11EdgeS002G033082P05LogP1 = N3.frac (32062800026659704780625) (5655284172767404692322129) := rfl
  have hBridge2 : q11EdgeS002G033082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G033082P05LogY = N3.frac (179060883575) (2378084139127) := rfl
  have hInt4 : (2378084139127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2378084139127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5655284172767404692322129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (179060883575 : Int) * (179060883575 : Int) * (5655284172767404692322129 : Int) = (32062800026659704780625 : Int) * 2378084139127 * 2378084139127 := rfl
  have hBridge8 : (q11EdgeS002G033082P05LogY * q11EdgeS002G033082P05LogY) = N3.frac (32062800026659704780625) (5655284172767404692322129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P05LogY ^ 2) = (q11EdgeS002G033082P05LogY * q11EdgeS002G033082P05LogY) := pow_two q11EdgeS002G033082P05LogY
  have hBridge10 : (q11EdgeS002G033082P05LogY ^ 2) = N3.frac (32062800026659704780625) (5655284172767404692322129) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5655284172767404692322129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5655284172767404692322129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (32062800026659704780625 : Int) * (5655284172767404692322129 : Int) = (32062800026659704780625 : Int) * 1 * 5655284172767404692322129 := rfl
  have hBridge15 : (q11EdgeS002G033082P05LogP0 * (q11EdgeS002G033082P05LogY ^ 2)) = N3.frac (32062800026659704780625) (5655284172767404692322129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5655284172767404692322129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5655284172767404692322129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32062800026659704780625 : Int) * 5655284172767404692322129 = (32062800026659704780625 : Int) * 5655284172767404692322129 := rfl
  have hBridge19 : (q11EdgeS002G033082P05LogP0 * (q11EdgeS002G033082P05LogY ^ 2)) = q11EdgeS002G033082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P05LogY ^ 2) 0 q11EdgeS002G033082P05LogP0 q11EdgeS002G033082P05LogP1 q11EdgeS002G033082P05LogP0_exact hBridge19
theorem q11EdgeS002G033082P05LogP2_exact : (q11EdgeS002G033082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G033082P05LogP2 := by
  have hBridge1 : q11EdgeS002G033082P05LogP2 = N3.frac (1028023145549569565591186358990079479375390625) (31982239074753508804604642079882397476162303092641) := rfl
  have hBridge2 : q11EdgeS002G033082P05LogP1 = N3.frac (32062800026659704780625) (5655284172767404692322129) := rfl
  have hBridge3 : q11EdgeS002G033082P05LogY = N3.frac (179060883575) (2378084139127) := rfl
  have hInt4 : (2378084139127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2378084139127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5655284172767404692322129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (179060883575 : Int) * (179060883575 : Int) * (5655284172767404692322129 : Int) = (32062800026659704780625 : Int) * 2378084139127 * 2378084139127 := rfl
  have hBridge8 : (q11EdgeS002G033082P05LogY * q11EdgeS002G033082P05LogY) = N3.frac (32062800026659704780625) (5655284172767404692322129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P05LogY ^ 2) = (q11EdgeS002G033082P05LogY * q11EdgeS002G033082P05LogY) := pow_two q11EdgeS002G033082P05LogY
  have hBridge10 : (q11EdgeS002G033082P05LogY ^ 2) = N3.frac (32062800026659704780625) (5655284172767404692322129) := hBridge9.trans hBridge8
  have hInt11 : (5655284172767404692322129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5655284172767404692322129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31982239074753508804604642079882397476162303092641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32062800026659704780625 : Int) * (32062800026659704780625 : Int) * (31982239074753508804604642079882397476162303092641 : Int) = (1028023145549569565591186358990079479375390625 : Int) * 5655284172767404692322129 * 5655284172767404692322129 := rfl
  have hBridge15 : (q11EdgeS002G033082P05LogP1 * (q11EdgeS002G033082P05LogY ^ 2)) = N3.frac (1028023145549569565591186358990079479375390625) (31982239074753508804604642079882397476162303092641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31982239074753508804604642079882397476162303092641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31982239074753508804604642079882397476162303092641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1028023145549569565591186358990079479375390625 : Int) * 31982239074753508804604642079882397476162303092641 = (1028023145549569565591186358990079479375390625 : Int) * 31982239074753508804604642079882397476162303092641 := rfl
  have hBridge19 : (q11EdgeS002G033082P05LogP1 * (q11EdgeS002G033082P05LogY ^ 2)) = q11EdgeS002G033082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P05LogY ^ 2) 1 q11EdgeS002G033082P05LogP1 q11EdgeS002G033082P05LogP2 q11EdgeS002G033082P05LogP1_exact hBridge19
theorem q11EdgeS002G033082P05LogP3_exact : (q11EdgeS002G033082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G033082P05LogP3 := by
  have hBridge1 : q11EdgeS002G033082P05LogP3 = N3.frac (32961300538533532635638099931729475810450383874502812534289306640625) (180868650449116763481077261163112268643154299362845643341669500604501352689) := rfl
  have hBridge2 : q11EdgeS002G033082P05LogP2 = N3.frac (1028023145549569565591186358990079479375390625) (31982239074753508804604642079882397476162303092641) := rfl
  have hBridge3 : q11EdgeS002G033082P05LogY = N3.frac (179060883575) (2378084139127) := rfl
  have hInt4 : (2378084139127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2378084139127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5655284172767404692322129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (179060883575 : Int) * (179060883575 : Int) * (5655284172767404692322129 : Int) = (32062800026659704780625 : Int) * 2378084139127 * 2378084139127 := rfl
  have hBridge8 : (q11EdgeS002G033082P05LogY * q11EdgeS002G033082P05LogY) = N3.frac (32062800026659704780625) (5655284172767404692322129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P05LogY ^ 2) = (q11EdgeS002G033082P05LogY * q11EdgeS002G033082P05LogY) := pow_two q11EdgeS002G033082P05LogY
  have hBridge10 : (q11EdgeS002G033082P05LogY ^ 2) = N3.frac (32062800026659704780625) (5655284172767404692322129) := hBridge9.trans hBridge8
  have hInt11 : (31982239074753508804604642079882397476162303092641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5655284172767404692322129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (180868650449116763481077261163112268643154299362845643341669500604501352689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1028023145549569565591186358990079479375390625 : Int) * (32062800026659704780625 : Int) * (180868650449116763481077261163112268643154299362845643341669500604501352689 : Int) = (32961300538533532635638099931729475810450383874502812534289306640625 : Int) * 31982239074753508804604642079882397476162303092641 * 5655284172767404692322129 := rfl
  have hBridge15 : (q11EdgeS002G033082P05LogP2 * (q11EdgeS002G033082P05LogY ^ 2)) = N3.frac (32961300538533532635638099931729475810450383874502812534289306640625) (180868650449116763481077261163112268643154299362845643341669500604501352689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (180868650449116763481077261163112268643154299362845643341669500604501352689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (180868650449116763481077261163112268643154299362845643341669500604501352689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32961300538533532635638099931729475810450383874502812534289306640625 : Int) * 180868650449116763481077261163112268643154299362845643341669500604501352689 = (32961300538533532635638099931729475810450383874502812534289306640625 : Int) * 180868650449116763481077261163112268643154299362845643341669500604501352689 := rfl
  have hBridge19 : (q11EdgeS002G033082P05LogP2 * (q11EdgeS002G033082P05LogY ^ 2)) = q11EdgeS002G033082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P05LogY ^ 2) 2 q11EdgeS002G033082P05LogP2 q11EdgeS002G033082P05LogP3 q11EdgeS002G033082P05LogP2_exact hBridge19
theorem q11EdgeS002G033082P05LogP4_exact : (q11EdgeS002G033082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G033082P05LogP4 := by
  have hBridge1 : q11EdgeS002G033082P05LogP4 = N3.frac (1056831587785631491732697077524246346012628360479498173037860222322432049983886871337890625) (1022863616234690174943027005616615600451120094681183926666071723295390769935891167442112833028354881) := rfl
  have hBridge2 : q11EdgeS002G033082P05LogP3 = N3.frac (32961300538533532635638099931729475810450383874502812534289306640625) (180868650449116763481077261163112268643154299362845643341669500604501352689) := rfl
  have hBridge3 : q11EdgeS002G033082P05LogY = N3.frac (179060883575) (2378084139127) := rfl
  have hInt4 : (2378084139127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2378084139127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5655284172767404692322129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (179060883575 : Int) * (179060883575 : Int) * (5655284172767404692322129 : Int) = (32062800026659704780625 : Int) * 2378084139127 * 2378084139127 := rfl
  have hBridge8 : (q11EdgeS002G033082P05LogY * q11EdgeS002G033082P05LogY) = N3.frac (32062800026659704780625) (5655284172767404692322129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P05LogY ^ 2) = (q11EdgeS002G033082P05LogY * q11EdgeS002G033082P05LogY) := pow_two q11EdgeS002G033082P05LogY
  have hBridge10 : (q11EdgeS002G033082P05LogY ^ 2) = N3.frac (32062800026659704780625) (5655284172767404692322129) := hBridge9.trans hBridge8
  have hInt11 : (180868650449116763481077261163112268643154299362845643341669500604501352689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5655284172767404692322129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1022863616234690174943027005616615600451120094681183926666071723295390769935891167442112833028354881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32961300538533532635638099931729475810450383874502812534289306640625 : Int) * (32062800026659704780625 : Int) * (1022863616234690174943027005616615600451120094681183926666071723295390769935891167442112833028354881 : Int) = (1056831587785631491732697077524246346012628360479498173037860222322432049983886871337890625 : Int) * 180868650449116763481077261163112268643154299362845643341669500604501352689 * 5655284172767404692322129 := rfl
  have hBridge15 : (q11EdgeS002G033082P05LogP3 * (q11EdgeS002G033082P05LogY ^ 2)) = N3.frac (1056831587785631491732697077524246346012628360479498173037860222322432049983886871337890625) (1022863616234690174943027005616615600451120094681183926666071723295390769935891167442112833028354881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1022863616234690174943027005616615600451120094681183926666071723295390769935891167442112833028354881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1022863616234690174943027005616615600451120094681183926666071723295390769935891167442112833028354881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1056831587785631491732697077524246346012628360479498173037860222322432049983886871337890625 : Int) * 1022863616234690174943027005616615600451120094681183926666071723295390769935891167442112833028354881 = (1056831587785631491732697077524246346012628360479498173037860222322432049983886871337890625 : Int) * 1022863616234690174943027005616615600451120094681183926666071723295390769935891167442112833028354881 := rfl
  have hBridge19 : (q11EdgeS002G033082P05LogP3 * (q11EdgeS002G033082P05LogY ^ 2)) = q11EdgeS002G033082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P05LogY ^ 2) 3 q11EdgeS002G033082P05LogP3 q11EdgeS002G033082P05LogP4 q11EdgeS002G033082P05LogP3_exact hBridge19
theorem q11EdgeS002G033082P05LogP5_exact : (q11EdgeS002G033082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G033082P05LogP5 := by
  have hBridge1 : q11EdgeS002G033082P05LogP5 = N3.frac (33884979861027963526331229095075140185231817146525110230975037997318069980393235041464667309275936985015869140625) (5784584419791675922383294273883845573596619042360502490766987800587269556551762370925698785288447898054576001511092581461649) := rfl
  have hBridge2 : q11EdgeS002G033082P05LogP4 = N3.frac (1056831587785631491732697077524246346012628360479498173037860222322432049983886871337890625) (1022863616234690174943027005616615600451120094681183926666071723295390769935891167442112833028354881) := rfl
  have hBridge3 : q11EdgeS002G033082P05LogY = N3.frac (179060883575) (2378084139127) := rfl
  have hInt4 : (2378084139127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2378084139127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5655284172767404692322129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (179060883575 : Int) * (179060883575 : Int) * (5655284172767404692322129 : Int) = (32062800026659704780625 : Int) * 2378084139127 * 2378084139127 := rfl
  have hBridge8 : (q11EdgeS002G033082P05LogY * q11EdgeS002G033082P05LogY) = N3.frac (32062800026659704780625) (5655284172767404692322129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P05LogY ^ 2) = (q11EdgeS002G033082P05LogY * q11EdgeS002G033082P05LogY) := pow_two q11EdgeS002G033082P05LogY
  have hBridge10 : (q11EdgeS002G033082P05LogY ^ 2) = N3.frac (32062800026659704780625) (5655284172767404692322129) := hBridge9.trans hBridge8
  have hInt11 : (1022863616234690174943027005616615600451120094681183926666071723295390769935891167442112833028354881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5655284172767404692322129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5784584419791675922383294273883845573596619042360502490766987800587269556551762370925698785288447898054576001511092581461649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1056831587785631491732697077524246346012628360479498173037860222322432049983886871337890625 : Int) * (32062800026659704780625 : Int) * (5784584419791675922383294273883845573596619042360502490766987800587269556551762370925698785288447898054576001511092581461649 : Int) = (33884979861027963526331229095075140185231817146525110230975037997318069980393235041464667309275936985015869140625 : Int) * 1022863616234690174943027005616615600451120094681183926666071723295390769935891167442112833028354881 * 5655284172767404692322129 := rfl
  have hBridge15 : (q11EdgeS002G033082P05LogP4 * (q11EdgeS002G033082P05LogY ^ 2)) = N3.frac (33884979861027963526331229095075140185231817146525110230975037997318069980393235041464667309275936985015869140625) (5784584419791675922383294273883845573596619042360502490766987800587269556551762370925698785288447898054576001511092581461649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5784584419791675922383294273883845573596619042360502490766987800587269556551762370925698785288447898054576001511092581461649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5784584419791675922383294273883845573596619042360502490766987800587269556551762370925698785288447898054576001511092581461649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33884979861027963526331229095075140185231817146525110230975037997318069980393235041464667309275936985015869140625 : Int) * 5784584419791675922383294273883845573596619042360502490766987800587269556551762370925698785288447898054576001511092581461649 = (33884979861027963526331229095075140185231817146525110230975037997318069980393235041464667309275936985015869140625 : Int) * 5784584419791675922383294273883845573596619042360502490766987800587269556551762370925698785288447898054576001511092581461649 := rfl
  have hBridge19 : (q11EdgeS002G033082P05LogP4 * (q11EdgeS002G033082P05LogY ^ 2)) = q11EdgeS002G033082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P05LogY ^ 2) 4 q11EdgeS002G033082P05LogP4 q11EdgeS002G033082P05LogP5 q11EdgeS002G033082P05LogP4_exact hBridge19
theorem q11EdgeS002G033082P05LogP6_exact : (q11EdgeS002G033082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G033082P05LogP6 := by
  have hBridge1 : q11EdgeS002G033082P05LogP6 = N3.frac (1086447333191530948544481979579316006104257514245422027918777775631740132619493792672461163256197373530295661728735065519809722900390625) (32713468715284785608089356784256985460249825140308553313222223911167097251590350661383255667781274144307693167887531686949318264570456402830767530721) := rfl
  have hBridge2 : q11EdgeS002G033082P05LogP5 = N3.frac (33884979861027963526331229095075140185231817146525110230975037997318069980393235041464667309275936985015869140625) (5784584419791675922383294273883845573596619042360502490766987800587269556551762370925698785288447898054576001511092581461649) := rfl
  have hBridge3 : q11EdgeS002G033082P05LogY = N3.frac (179060883575) (2378084139127) := rfl
  have hInt4 : (2378084139127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2378084139127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5655284172767404692322129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (179060883575 : Int) * (179060883575 : Int) * (5655284172767404692322129 : Int) = (32062800026659704780625 : Int) * 2378084139127 * 2378084139127 := rfl
  have hBridge8 : (q11EdgeS002G033082P05LogY * q11EdgeS002G033082P05LogY) = N3.frac (32062800026659704780625) (5655284172767404692322129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P05LogY ^ 2) = (q11EdgeS002G033082P05LogY * q11EdgeS002G033082P05LogY) := pow_two q11EdgeS002G033082P05LogY
  have hBridge10 : (q11EdgeS002G033082P05LogY ^ 2) = N3.frac (32062800026659704780625) (5655284172767404692322129) := hBridge9.trans hBridge8
  have hInt11 : (5784584419791675922383294273883845573596619042360502490766987800587269556551762370925698785288447898054576001511092581461649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5655284172767404692322129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32713468715284785608089356784256985460249825140308553313222223911167097251590350661383255667781274144307693167887531686949318264570456402830767530721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33884979861027963526331229095075140185231817146525110230975037997318069980393235041464667309275936985015869140625 : Int) * (32062800026659704780625 : Int) * (32713468715284785608089356784256985460249825140308553313222223911167097251590350661383255667781274144307693167887531686949318264570456402830767530721 : Int) = (1086447333191530948544481979579316006104257514245422027918777775631740132619493792672461163256197373530295661728735065519809722900390625 : Int) * 5784584419791675922383294273883845573596619042360502490766987800587269556551762370925698785288447898054576001511092581461649 * 5655284172767404692322129 := rfl
  have hBridge15 : (q11EdgeS002G033082P05LogP5 * (q11EdgeS002G033082P05LogY ^ 2)) = N3.frac (1086447333191530948544481979579316006104257514245422027918777775631740132619493792672461163256197373530295661728735065519809722900390625) (32713468715284785608089356784256985460249825140308553313222223911167097251590350661383255667781274144307693167887531686949318264570456402830767530721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32713468715284785608089356784256985460249825140308553313222223911167097251590350661383255667781274144307693167887531686949318264570456402830767530721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32713468715284785608089356784256985460249825140308553313222223911167097251590350661383255667781274144307693167887531686949318264570456402830767530721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1086447333191530948544481979579316006104257514245422027918777775631740132619493792672461163256197373530295661728735065519809722900390625 : Int) * 32713468715284785608089356784256985460249825140308553313222223911167097251590350661383255667781274144307693167887531686949318264570456402830767530721 = (1086447333191530948544481979579316006104257514245422027918777775631740132619493792672461163256197373530295661728735065519809722900390625 : Int) * 32713468715284785608089356784256985460249825140308553313222223911167097251590350661383255667781274144307693167887531686949318264570456402830767530721 := rfl
  have hBridge19 : (q11EdgeS002G033082P05LogP5 * (q11EdgeS002G033082P05LogY ^ 2)) = q11EdgeS002G033082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P05LogY ^ 2) 5 q11EdgeS002G033082P05LogP5 q11EdgeS002G033082P05LogP6 q11EdgeS002G033082P05LogP5_exact hBridge19
def q11EdgeS002G033082P05LogPositive : QI := ⟨((232003909023 : Rat) / 274877906944), ((464007818047 : Rat) / 549755813888)⟩
theorem q11EdgeS002G033082P05LogPositive_exact : logPos q11EdgeS002G033082P05LogArgument q11EdgeS002G033082P05LogK = q11EdgeS002G033082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G033082P05LogArgument q11EdgeS002G033082P05LogK q11EdgeS002G033082P05LogDown q11EdgeS002G033082P05LogUp q11EdgeS002G033082P05LogY q11EdgeS002G033082P05LogH0 q11EdgeS002G033082P05LogP6 q11EdgeS002G033082P05LogPositive
    q11EdgeS002G033082P05LogDown_exact q11EdgeS002G033082P05LogUp_exact q11EdgeS002G033082P05LogY_exact q11EdgeS002G033082P05LogH0_exact q11EdgeS002G033082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082P05LogDown = N3.frac (1278572511351) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G033082P05LogUp = N3.frac (159821563919) (137438953472) := rfl
  have hBridge6 : q11EdgeS002G033082P05LogY = N3.frac (179060883575) (2378084139127) := rfl
  have hBridge7 : q11EdgeS002G033082P05LogH0 = N3.frac (573759817852437238800390179990547100829480925253251969851265210472061234558488835531858626993407479680579325600314867845563876) (572673857559375916315946133114500711786065285193689746585931792258139686098624474721644179743556341907403024149598165564703251) := rfl
  have hBridge8 : q11EdgeS002G033082P05LogP6 = N3.frac (1086447333191530948544481979579316006104257514245422027918777775631740132619493792672461163256197373530295661728735065519809722900390625) (32713468715284785608089356784256985460249825140308553313222223911167097251590350661383255667781274144307693167887531686949318264570456402830767530721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1278572511351 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1278572511350 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G033082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2378084139127 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2378084139126 rfl
  have hInt15 : (0 : Int) * 2378084139127 ≤ (179060883575 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 179060883575 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G033082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2378084139127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (572673857559375916315946133114500711786065285193689746585931792258139686098624474721644179743556341907403024149598165564703251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1361866617554626697239583553310101972508193806334455420462532393521338318774361393187273772139465234970287793833033544819915746471553201877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (179060883575 : Int) * (573759817852437238800390179990547100829480925253251969851265210472061234558488835531858626993407479680579325600314867845563876 : Int) * (1361866617554626697239583553310101972508193806334455420462532393521338318774361393187273772139465234970287793833033544819915746471553201877 : Int) = (102737939944488470946831138683860649022181469884455828363676809918785627511548335907107460811425889011618392809869997534636024280661736700 : Int) * 2378084139127 * 572673857559375916315946133114500711786065285193689746585931792258139686098624474721644179743556341907403024149598165564703251 := rfl
  have hBridge21 : (q11EdgeS002G033082P05LogY * q11EdgeS002G033082P05LogH0) = N3.frac (102737939944488470946831138683860649022181469884455828363676809918785627511548335907107460811425889011618392809869997534636024280661736700) (1361866617554626697239583553310101972508193806334455420462532393521338318774361393187273772139465234970287793833033544819915746471553201877) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1361866617554626697239583553310101972508193806334455420462532393521338318774361393187273772139465234970287793833033544819915746471553201877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1361866617554626697239583553310101972508193806334455420462532393521338318774361393187273772139465234970287793833033544819915746471553201877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (102737939944488470946831138683860649022181469884455828363676809918785627511548335907107460811425889011618392809869997534636024280661736700 : Int) * (1361866617554626697239583553310101972508193806334455420462532393521338318774361393187273772139465234970287793833033544819915746471553201877 : Int) = (205475879888976941893662277367721298044362939768911656727353619837571255023096671814214921622851778023236785619739995069272048561323473400 : Int) * 1 * 1361866617554626697239583553310101972508193806334455420462532393521338318774361393187273772139465234970287793833033544819915746471553201877 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G033082P05LogY * q11EdgeS002G033082P05LogH0)) = N3.frac (205475879888976941893662277367721298044362939768911656727353619837571255023096671814214921622851778023236785619739995069272048561323473400) (1361866617554626697239583553310101972508193806334455420462532393521338318774361393187273772139465234970287793833033544819915746471553201877) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2378084139127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (32713468715284785608089356784256985460249825140308553313222223911167097251590350661383255667781274144307693167887531686949318264570456402830767530721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (77795381087646066049453937235580930334574361297142947993028855936232241389395726784235654637728174833597144074559080272915803586080571439163290929163312810620567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (179060883575 : Int) * (1086447333191530948544481979579316006104257514245422027918777775631740132619493792672461163256197373530295661728735065519809722900390625 : Int) * (77795381087646066049453937235580930334574361297142947993028855936232241389395726784235654637728174833597144074559080272915803586080571439163290929163312810620567 : Int) = (194540219438977956353332803454137430847168444070118417717904666838692491961634237785158756462527025798929058220136612799062645648419857025146484375 : Int) * 2378084139127 * 32713468715284785608089356784256985460249825140308553313222223911167097251590350661383255667781274144307693167887531686949318264570456402830767530721 := rfl
  have hBridge31 : (q11EdgeS002G033082P05LogY * q11EdgeS002G033082P05LogP6) = N3.frac (194540219438977956353332803454137430847168444070118417717904666838692491961634237785158756462527025798929058220136612799062645648419857025146484375) (77795381087646066049453937235580930334574361297142947993028855936232241389395726784235654637728174833597144074559080272915803586080571439163290929163312810620567) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2378084139127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2378084139127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5655284172767404692322129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (179060883575 : Int) * (179060883575 : Int) * (5655284172767404692322129 : Int) = (32062800026659704780625 : Int) * 2378084139127 * 2378084139127 := rfl
  have hBridge36 : (q11EdgeS002G033082P05LogY * q11EdgeS002G033082P05LogY) = N3.frac (32062800026659704780625) (5655284172767404692322129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G033082P05LogY ^ 2) = (q11EdgeS002G033082P05LogY * q11EdgeS002G033082P05LogY) := pow_two q11EdgeS002G033082P05LogY
  have hBridge38 : (q11EdgeS002G033082P05LogY ^ 2) = N3.frac (32062800026659704780625) (5655284172767404692322129) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5655284172767404692322129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5655284172767404692322129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5655284172767404692322129 - (32062800026659704780625 : Int) * 1) * (5655284172767404692322129 : Int) = (5623221372740744987541504 : Int) * 1 * 5655284172767404692322129 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G033082P05LogY ^ 2)) = N3.frac (5623221372740744987541504) (5655284172767404692322129) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (77795381087646066049453937235580930334574361297142947993028855936232241389395726784235654637728174833597144074559080272915803586080571439163290929163312810620567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5655284172767404692322129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (77354317885407303960132240271332884701530915171149783205191231893731666787906299092998667121304039037386815572184553420714443955940676347930369131469885713416192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5623221372740744987541504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (194540219438977956353332803454137430847168444070118417717904666838692491961634237785158756462527025798929058220136612799062645648419857025146484375 : Int) * 5655284172767404692322129 * (77354317885407303960132240271332884701530915171149783205191231893731666787906299092998667121304039037386815572184553420714443955940676347930369131469885713416192 : Int) = (194540219438977956353332803454137430847168444070118417717904666838692491961634237785158756462527025798929058220136612799062645648419857025146484375 : Int) * 77795381087646066049453937235580930334574361297142947993028855936232241389395726784235654637728174833597144074559080272915803586080571439163290929163312810620567 * (5623221372740744987541504 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G033082P05LogY * q11EdgeS002G033082P05LogP6) / ((1 : Rat) - (q11EdgeS002G033082P05LogY ^ 2))) = N3.frac (194540219438977956353332803454137430847168444070118417717904666838692491961634237785158756462527025798929058220136612799062645648419857025146484375) (77354317885407303960132240271332884701530915171149783205191231893731666787906299092998667121304039037386815572184553420714443955940676347930369131469885713416192) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (77354317885407303960132240271332884701530915171149783205191231893731666787906299092998667121304039037386815572184553420714443955940676347930369131469885713416192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (38677158942703651980066120135666442350765457585574891602595615946865833393953149546499333560652019518693407786092276710357221977970338173965184565734942856708096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (194540219438977956353332803454137430847168444070118417717904666838692491961634237785158756462527025798929058220136612799062645648419857025146484375 : Int) * (38677158942703651980066120135666442350765457585574891602595615946865833393953149546499333560652019518693407786092276710357221977970338173965184565734942856708096 : Int) = (194540219438977956353332803454137430847168444070118417717904666838692491961634237785158756462527025798929058220136612799062645648419857025146484375 : Int) * 1 * 77354317885407303960132240271332884701530915171149783205191231893731666787906299092998667121304039037386815572184553420714443955940676347930369131469885713416192 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G033082P05LogY * q11EdgeS002G033082P05LogP6) / ((1 : Rat) - (q11EdgeS002G033082P05LogY ^ 2)))) = N3.frac (194540219438977956353332803454137430847168444070118417717904666838692491961634237785158756462527025798929058220136612799062645648419857025146484375) (38677158942703651980066120135666442350765457585574891602595615946865833393953149546499333560652019518693407786092276710357221977970338173965184565734942856708096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS002G033082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G033082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS002G033082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G033082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((159821563919 : Int) * 1099511627776 - (1278572511351 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G033082P05LogUp - q11EdgeS002G033082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1278572511351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1278572511351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1278572511351 : Int) = (1 : Int) * 1099511627776 * (1278572511351 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G033082P05LogUp - q11EdgeS002G033082P05LogDown) / q11EdgeS002G033082P05LogDown) = N3.frac (1) (1278572511351) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1361866617554626697239583553310101972508193806334455420462532393521338318774361393187273772139465234970287793833033544819915746471553201877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (38677158942703651980066120135666442350765457585574891602595615946865833393953149546499333560652019518693407786092276710357221977970338173965184565734942856708096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1276346245109220515342181964476992597575260100323971422885655326246572502000453935034478007501516644116882456941045131441788325273021159740851090669253114271367168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((205475879888976941893662277367721298044362939768911656727353619837571255023096671814214921622851778023236785619739995069272048561323473400 : Int) * 38677158942703651980066120135666442350765457585574891602595615946865833393953149546499333560652019518693407786092276710357221977970338173965184565734942856708096 - (194540219438977956353332803454137430847168444070118417717904666838692491961634237785158756462527025798929058220136612799062645648419857025146484375 : Int) * 1361866617554626697239583553310101972508193806334455420462532393521338318774361393187273772139465234970287793833033544819915746471553201877) * (1276346245109220515342181964476992597575260100323971422885655326246572502000453935034478007501516644116882456941045131441788325273021159740851090669253114271367168 : Int) = (192572726562394472666105791489787589196981395467535055825979254354793743688363175570756095139105736506915903549267694178614753142353577970887855676489628822681225 : Int) * 1361866617554626697239583553310101972508193806334455420462532393521338318774361393187273772139465234970287793833033544819915746471553201877 * 38677158942703651980066120135666442350765457585574891602595615946865833393953149546499333560652019518693407786092276710357221977970338173965184565734942856708096 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G033082P05LogY * q11EdgeS002G033082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G033082P05LogY * q11EdgeS002G033082P05LogP6) / ((1 : Rat) - (q11EdgeS002G033082P05LogY ^ 2))))) = N3.frac (192572726562394472666105791489787589196981395467535055825979254354793743688363175570756095139105736506915903549267694178614753142353577970887855676489628822681225) (1276346245109220515342181964476992597575260100323971422885655326246572502000453935034478007501516644116882456941045131441788325273021159740851090669253114271367168) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G033082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1276346245109220515342181964476992597575260100323971422885655326246572502000453935034478007501516644116882456941045131441788325273021159740851090669253114271367168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (608609316401109941168871862638946818149213838731752120440318740008627177238680808560599330664404222544137218924067083092588579784880237455773873648287350784000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((192572726562394472666105791489787589196981395467535055825979254354793743688363175570756095139105736506915903549267694178614753142353577970887855676489628822681225 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1276346245109220515342181964476992597575260100323971422885655326246572502000453935034478007501516644116882456941045131441788325273021159740851090669253114271367168) * (608609316401109941168871862638946818149213838731752120440318740008627177238680808560599330664404222544137218924067083092588579784880237455773873648287350784000000000000000000000 : Int) = (513681663407384661681458740061205605897013804626708276185950921308784239187943124879920844525402473722989536932100187947984867293741476080135533460276501267344469510439771361053 : Int) * 1276346245109220515342181964476992597575260100323971422885655326246572502000453935034478007501516644116882456941045131441788325273021159740851090669253114271367168 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G033082P05LogY * q11EdgeS002G033082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G033082P05LogY * q11EdgeS002G033082P05LogP6) / ((1 : Rat) - (q11EdgeS002G033082P05LogY ^ 2))))) + ((q11EdgeS002G033082P05LogK : Rat) * L2.lo)) = N3.frac (513681663407384661681458740061205605897013804626708276185950921308784239187943124879920844525402473722989536932100187947984867293741476080135533460276501267344469510439771361053) (608609316401109941168871862638946818149213838731752120440318740008627177238680808560599330664404222544137218924067083092588579784880237455773873648287350784000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1361866617554626697239583553310101972508193806334455420462532393521338318774361393187273772139465234970287793833033544819915746471553201877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (38677158942703651980066120135666442350765457585574891602595615946865833393953149546499333560652019518693407786092276710357221977970338173965184565734942856708096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1276346245109220515342181964476992597575260100323971422885655326246572502000453935034478007501516644116882456941045131441788325273021159740851090669253114271367168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((205475879888976941893662277367721298044362939768911656727353619837571255023096671814214921622851778023236785619739995069272048561323473400 : Int) * 38677158942703651980066120135666442350765457585574891602595615946865833393953149546499333560652019518693407786092276710357221977970338173965184565734942856708096 + (194540219438977956353332803454137430847168444070118417717904666838692491961634237785158756462527025798929058220136612799062645648419857025146484375 : Int) * 1361866617554626697239583553310101972508193806334455420462532393521338318774361393187273772139465234970287793833033544819915746471553201877) * (1276346245109220515342181964476992597575260100323971422885655326246572502000453935034478007501516644116882456941045131441788325273021159740851090669253114271367168 : Int) = (192572726562407312320588764034906909162009368537970968943287882170363125396374529275225562998799556984842430332970423496457282158798316105500651387053288490649975 : Int) * 1361866617554626697239583553310101972508193806334455420462532393521338318774361393187273772139465234970287793833033544819915746471553201877 * 38677158942703651980066120135666442350765457585574891602595615946865833393953149546499333560652019518693407786092276710357221977970338173965184565734942856708096 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G033082P05LogY * q11EdgeS002G033082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G033082P05LogY * q11EdgeS002G033082P05LogP6) / ((1 : Rat) - (q11EdgeS002G033082P05LogY ^ 2))))) = N3.frac (192572726562407312320588764034906909162009368537970968943287882170363125396374529275225562998799556984842430332970423496457282158798316105500651387053288490649975) (1276346245109220515342181964476992597575260100323971422885655326246572502000453935034478007501516644116882456941045131441788325273021159740851090669253114271367168) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1276346245109220515342181964476992597575260100323971422885655326246572502000453935034478007501516644116882456941045131441788325273021159740851090669253114271367168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1278572511351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (16156281583661019181546607145278387311079241776252802821337409192994588632917138418157949462044514482492182999253735841035295256620521009377861907205735623688192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((192572726562407312320588764034906909162009368537970968943287882170363125396374529275225562998799556984842430332970423496457282158798316105500651387053288490649975 : Int) * 1278572511351 + (1 : Int) * 1276346245109220515342181964476992597575260100323971422885655326246572502000453935034478007501516644116882456941045131441788325273021159740851090669253114271367168) * (16156281583661019181546607145278387311079241776252802821337409192994588632917138418157949462044514482492182999253735841035295256620521009377861907205735623688192 : Int) = (2437629450169690773522062691213858944992189038815641231969892840799763321395625063327459458015844438981235954751459735830198024012003638594405811561643018941017 : Int) * 1276346245109220515342181964476992597575260100323971422885655326246572502000453935034478007501516644116882456941045131441788325273021159740851090669253114271367168 * 1278572511351 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G033082P05LogY * q11EdgeS002G033082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G033082P05LogY * q11EdgeS002G033082P05LogP6) / ((1 : Rat) - (q11EdgeS002G033082P05LogY ^ 2))))) + ((q11EdgeS002G033082P05LogUp - q11EdgeS002G033082P05LogDown) / q11EdgeS002G033082P05LogDown)) = N3.frac (2437629450169690773522062691213858944992189038815641231969892840799763321395625063327459458015844438981235954751459735830198024012003638594405811561643018941017) (16156281583661019181546607145278387311079241776252802821337409192994588632917138418157949462044514482492182999253735841035295256620521009377861907205735623688192) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G033082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (16156281583661019181546607145278387311079241776252802821337409192994588632917138418157949462044514482492182999253735841035295256620521009377861907205735623688192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (7703915397482404318593314716948693900622959983946229372662262531754774395426339348868345957777268639799205302836292191045425060568104271592074349978320896000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2437629450169690773522062691213858944992189038815641231969892840799763321395625063327459458015844438981235954751459735830198024012003638594405811561643018941017 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 16156281583661019181546607145278387311079241776252802821337409192994588632917138418157949462044514482492182999253735841035295256620521009377861907205735623688192) * (7703915397482404318593314716948693900622959983946229372662262531754774395426339348868345957777268639799205302836292191045425060568104271592074349978320896000000000000000000000 : Int) = (6502299536808440392276957469638715495283863302809607281969389654070643020015729590226037794935753234916102543600462146659924311736506924773592804229343849008378849834895076653 : Int) * 16156281583661019181546607145278387311079241776252802821337409192994588632917138418157949462044514482492182999253735841035295256620521009377861907205735623688192 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G033082P05LogY * q11EdgeS002G033082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G033082P05LogY * q11EdgeS002G033082P05LogP6) / ((1 : Rat) - (q11EdgeS002G033082P05LogY ^ 2))))) + ((q11EdgeS002G033082P05LogUp - q11EdgeS002G033082P05LogDown) / q11EdgeS002G033082P05LogDown)) + ((q11EdgeS002G033082P05LogK : Rat) * L2.hi)) = N3.frac (6502299536808440392276957469638715495283863302809607281969389654070643020015729590226037794935753234916102543600462146659924311736506924773592804229343849008378849834895076653) (7703915397482404318593314716948693900622959983946229372662262531754774395426339348868345957777268639799205302836292191045425060568104271592074349978320896000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (608609316401109941168871862638946818149213838731752120440318740008627177238680808560599330664404222544137218924067083092588579784880237455773873648287350784000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (928015636092 : Int) * 608609316401109941168871862638946818149213838731752120440318740008627177238680808560599330664404222544137218924067083092588579784880237455773873648287350784000000000000000000000 ≤ (513681663407384661681458740061205605897013804626708276185950921308784239187943124879920844525402473722989536932100187947984867293741476080135533460276501267344469510439771361053 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 243513715700432885955156431139862222278806185813683718334123704276278966712345526881366498193064900079972873156769257236508215634793141776507219288749728206834834800651039408128 rfl
  have hInt114 : (513681663407384661681458740061205605897013804626708276185950921308784239187943124879920844525402473722989536932100187947984867293741476080135533460276501267344469510439771361053 : Int) * 1099511627776 < ((928015636092 : Int)+1) * 608609316401109941168871862638946818149213838731752120440318740008627177238680808560599330664404222544137218924067083092588579784880237455773873648287350784000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 365095600700677055213715431499084595870407652918068402106195035732348210526335281679232832471339322464164345767297825856080364150087095679266654359537622577165165199348960591871 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G033082P05LogY * q11EdgeS002G033082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G033082P05LogY * q11EdgeS002G033082P05LogP6) / ((1 : Rat) - (q11EdgeS002G033082P05LogY ^ 2))))) + ((q11EdgeS002G033082P05LogK : Rat) * L2.lo))) = N3.frac (928015636092) 1099511627776 := root129_rdn_cert (928015636092 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (7703915397482404318593314716948693900622959983946229372662262531754774395426339348868345957777268639799205302836292191045425060568104271592074349978320896000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((928015636094 : Int)-1) * 7703915397482404318593314716948693900622959983946229372662262531754774395426339348868345957777268639799205302836292191045425060568104271592074349978320896000000000000000000000 < (6502299536808440392276957469638715495283863302809607281969389654070643020015729590226037794935753234916102543600462146659924311736506924773592804229343849008378849834895076653 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2088749113920302432705754617149052795717777229416725289458679371223570107146761969250451483861221600357751941295805261690852513439696725525385586102093316856154576908323913727 rfl
  have hInt118 : (6502299536808440392276957469638715495283863302809607281969389654070643020015729590226037794935753234916102543600462146659924311736506924773592804229343849008378849834895076653 : Int) * 1099511627776 ≤ (928015636094 : Int) * 7703915397482404318593314716948693900622959983946229372662262531754774395426339348868345957777268639799205302836292191045425060568104271592074349978320896000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5615166283562101885887560099799641104905182754529504083203583160531204288279577379617894473916047039441453361540486929354572547128407546066688763876227579143845423091676086272 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G033082P05LogY * q11EdgeS002G033082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G033082P05LogY * q11EdgeS002G033082P05LogP6) / ((1 : Rat) - (q11EdgeS002G033082P05LogY ^ 2))))) + ((q11EdgeS002G033082P05LogUp - q11EdgeS002G033082P05LogDown) / q11EdgeS002G033082P05LogDown)) + ((q11EdgeS002G033082P05LogK : Rat) * L2.hi))) = N3.frac (928015636094) 1099511627776 := root129_rup_cert (928015636094 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G033082P05LogPositive.lo = N3.frac (232003909023) (274877906944) := rfl
  have hBridge121 : q11EdgeS002G033082P05LogPositive.hi = N3.frac (464007818047) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (928015636092 : Int) * 274877906944 = (232003909023 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G033082P05LogY * q11EdgeS002G033082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G033082P05LogY * q11EdgeS002G033082P05LogP6) / ((1 : Rat) - (q11EdgeS002G033082P05LogY ^ 2))))) + ((q11EdgeS002G033082P05LogK : Rat) * L2.lo))) = q11EdgeS002G033082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (928015636094 : Int) * 549755813888 = (464007818047 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G033082P05LogY * q11EdgeS002G033082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G033082P05LogY * q11EdgeS002G033082P05LogP6) / ((1 : Rat) - (q11EdgeS002G033082P05LogY ^ 2))))) + ((q11EdgeS002G033082P05LogUp - q11EdgeS002G033082P05LogDown) / q11EdgeS002G033082P05LogDown)) + ((q11EdgeS002G033082P05LogK : Rat) * L2.hi))) = q11EdgeS002G033082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G033082P05LogValue : QI := ⟨((232003909023 : Rat) / 274877906944), ((464007818047 : Rat) / 549755813888)⟩
theorem q11EdgeS002G033082P05LogValue_exact : logI q11EdgeS002G033082P05LogArgument = q11EdgeS002G033082P05LogValue := by
  refine q11LogI082_exact q11EdgeS002G033082P05LogArgument q11EdgeS002G033082P05LogK q11EdgeS002G033082P05LogPositive q11EdgeS002G033082P05LogValue q11EdgeS002G033082P05LogK_exact q11EdgeS002G033082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082P05LogArgument = N3.frac (859026283630979227625118290886301) (369360900156925575545416900000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (369360900156925575545416900000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 369360900156925575545416899999999 rfl
  have hInt7 : (0 : Int) * 369360900156925575545416900000000 < (859026283630979227625118290886301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 859026283630979227625118290886300 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G033082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G033082P05LogPositive.lo = N3.frac (232003909023) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G033082P05LogPositive.hi = N3.frac (464007818047) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G033082P05LogValue.lo = N3.frac (232003909023) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G033082P05LogValue.hi = N3.frac (464007818047) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (232003909023 : Int) * 274877906944 = (232003909023 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G033082P05LogPositive.lo = q11EdgeS002G033082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (464007818047 : Int) * 549755813888 = (464007818047 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G033082P05LogPositive.hi = q11EdgeS002G033082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G033082P05AtanMagnitude : Rat := ((29060198014450651 : Rat) / 3811977832031250)
def q11EdgeS002G033082P05AtanReduced : Rat := ((3811977832031250 : Rat) / 29060198014450651)
def q11EdgeS002G033082P05AtanRatio : Rat := ((-812487452136803 : Rat) / 7061927640578462)
def q11EdgeS002G033082P05AtanDown : Rat := ((-7906299159 : Rat) / 68719476736)
def q11EdgeS002G033082P05AtanUp : Rat := ((-126500786543 : Rat) / 1099511627776)
def q11EdgeS002G033082P05AtanIndex : Nat := 1
theorem q11EdgeS002G033082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G033082P05AtanArgument = q11EdgeS002G033082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS002G033082P05AtanArgument = N3.frac (29060198014450651) (3811977832031250) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3811977832031250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3811977832031249 rfl
  have hInt5 : (0 : Int) * 3811977832031250 ≤ (29060198014450651 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29060198014450651 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G033082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G033082P05AtanMagnitude = N3.frac (29060198014450651) (3811977832031250) := rfl
  have hInt8 : (3811977832031250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3811977832031250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29060198014450651 : Int) * 3811977832031250 = (29060198014450651 : Int) * 3811977832031250 := rfl
  have hBridge11 : q11EdgeS002G033082P05AtanArgument = q11EdgeS002G033082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G033082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS002G033082P05AtanMagnitude = q11EdgeS002G033082P05AtanReduced := by
  have hBridge1 : q11EdgeS002G033082P05AtanMagnitude = N3.frac (29060198014450651) (3811977832031250) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3811977832031250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3811977832031249 rfl
  have hInt5 : (1 : Int) * 3811977832031250 < (29060198014450651 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25248220182419400 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G033082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3811977832031250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29060198014450651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29060198014450651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3811977832031250 * (29060198014450651 : Int) = (3811977832031250 : Int) * 1 * (29060198014450651 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G033082P05AtanMagnitude) = N3.frac (3811977832031250) (29060198014450651) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G033082P05AtanReduced = N3.frac (3811977832031250) (29060198014450651) := rfl
  have hInt14 : (29060198014450651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (29060198014450651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3811977832031250 : Int) * 29060198014450651 = (3811977832031250 : Int) * 29060198014450651 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G033082P05AtanMagnitude) = q11EdgeS002G033082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G033082P05AtanIndex_exact : atIdx q11EdgeS002G033082P05AtanReduced = q11EdgeS002G033082P05AtanIndex := by
  have hBridge1 : q11EdgeS002G033082P05AtanReduced = N3.frac (3811977832031250) (29060198014450651) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (29060198014450651 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29060198014450650 rfl
  have hInt12 : (1 : Int) * 29060198014450651 ≤ (3811977832031250 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1435624641799349 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G033082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (29060198014450651 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29060198014450650 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (3811977832031250 : Int) * 8 < (3 : Int) * 29060198014450651 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56684771387101952 rfl
  have hBridge25 : q11EdgeS002G033082P05AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G033082P05AtanIndex]
theorem q11EdgeS002G033082P05AtanRatio_exact : (q11EdgeS002G033082P05AtanReduced - (q11EdgeS002G033082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS002G033082P05AtanReduced * ((q11EdgeS002G033082P05AtanIndex : Rat) / 4)) = q11EdgeS002G033082P05AtanRatio := by
  have hBridge1 : q11EdgeS002G033082P05AtanReduced = N3.frac (3811977832031250) (29060198014450651) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G033082P05AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G033082P05AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G033082P05AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G033082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (29060198014450651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116240792057802604 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3811977832031250 : Int) * 4 - (1 : Int) * 29060198014450651) * (116240792057802604 : Int) = (-13812286686325651 : Int) * 29060198014450651 * 4 := rfl
  have hBridge16 : (q11EdgeS002G033082P05AtanReduced - ((q11EdgeS002G033082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (-13812286686325651) (116240792057802604) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (29060198014450651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (58120396028901302 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3811977832031250 : Int) * (1 : Int) * (58120396028901302 : Int) = (1905988916015625 : Int) * 29060198014450651 * 4 := rfl
  have hBridge22 : (q11EdgeS002G033082P05AtanReduced * ((q11EdgeS002G033082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (1905988916015625) (58120396028901302) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (58120396028901302 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58120396028901302 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 58120396028901302 + (1905988916015625 : Int) * 1) * (58120396028901302 : Int) = (60026384944916927 : Int) * 1 * 58120396028901302 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G033082P05AtanReduced * ((q11EdgeS002G033082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (60026384944916927) (58120396028901302) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (116240792057802604 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (58120396028901302 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7061927640578462 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (60026384944916927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-13812286686325651 : Int) * 58120396028901302 * (7061927640578462 : Int) = (-812487452136803 : Int) * 116240792057802604 * (60026384944916927 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G033082P05AtanReduced - ((q11EdgeS002G033082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G033082P05AtanReduced * ((q11EdgeS002G033082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-812487452136803) (7061927640578462) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G033082P05AtanRatio = N3.frac (-812487452136803) (7061927640578462) := rfl
  have hInt35 : (7061927640578462 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (7061927640578462 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-812487452136803 : Int) * 7061927640578462 = (-812487452136803 : Int) * 7061927640578462 := rfl
  have hBridge38 : ((q11EdgeS002G033082P05AtanReduced - ((q11EdgeS002G033082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G033082P05AtanReduced * ((q11EdgeS002G033082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G033082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G033082P05AtanDown_exact : rdn q11EdgeS002G033082P05AtanRatio = q11EdgeS002G033082P05AtanDown := by
  have hBridge1 : q11EdgeS002G033082P05AtanRatio = N3.frac (-812487452136803) (7061927640578462) := rfl
  have hInt2 : 0 < (7061927640578462 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-126500786544 : Int) * 7061927640578462 ≤ (-812487452136803 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3478418179175200 rfl
  have hInt4 : (-812487452136803 : Int) * 1099511627776 < ((-126500786544 : Int)+1) * 7061927640578462 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3583509461403261 rfl
  have hBridge5 : (rdn q11EdgeS002G033082P05AtanRatio) = N3.frac (-126500786544) 1099511627776 := root129_rdn_cert (-126500786544 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G033082P05AtanDown = N3.frac (-7906299159) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-126500786544 : Int) * 68719476736 = (-7906299159 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G033082P05AtanRatio) = q11EdgeS002G033082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G033082P05AtanUp_exact : rup q11EdgeS002G033082P05AtanRatio = q11EdgeS002G033082P05AtanUp := by
  have hBridge1 : q11EdgeS002G033082P05AtanRatio = N3.frac (-812487452136803) (7061927640578462) := rfl
  have hInt2 : 0 < (7061927640578462 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-126500786543 : Int)-1) * 7061927640578462 < (-812487452136803 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3478418179175199 rfl
  have hInt4 : (-812487452136803 : Int) * 1099511627776 ≤ (-126500786543 : Int) * 7061927640578462 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3583509461403262 rfl
  have hBridge5 : (rup q11EdgeS002G033082P05AtanRatio) = N3.frac (-126500786543) 1099511627776 := root129_rup_cert (-126500786543 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G033082P05AtanUp = N3.frac (-126500786543) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-126500786543 : Int) * 1099511627776 = (-126500786543 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G033082P05AtanRatio) = q11EdgeS002G033082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G033082P05AtanH0 : Rat := ((81839156922168697239217597328353981011960842185715942142774557466520760608813039211322161625246522565404045287 : Rat) / (35 * 2 ^ 360))
def q11EdgeS002G033082P05AtanH1 : Rat := ((17269363508037210350599465847232533853509658571337694496264330232677759759580090588511899 : Rat) / (105 * 2 ^ 288))
def q11EdgeS002G033082P05AtanH2 : Rat := ((730286974249519873534957528743789217991703244880703301866750597127 : Rat) / (35 * 2 ^ 216))
def q11EdgeS002G033082P05AtanH3 : Rat := ((22073637136305820854458703464147366653519125 : Rat) / (7 * 2 ^ 144))
def q11EdgeS002G033082P05AtanH4 : Rat := ((4671222292185605489557 : Rat) / (9 * 2 ^ 72))
def q11EdgeS002G033082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G033082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G033082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G033082P05AtanP1 : Rat := ((62509566391604107281 : Rat) / (1 * 2 ^ 72))
def q11EdgeS002G033082P05AtanP2 : Rat := ((3907445890466361733259276931348957212961 : Rat) / (1 * 2 ^ 144))
def q11EdgeS002G033082P05AtanP3 : Rat := ((244252748311707669229936861765454099147227197397858207669041 : Rat) / (1 * 2 ^ 216))
def q11EdgeS002G033082P05AtanP4 : Rat := ((15268133386922458575971969165791187002269496314868415914401454141859508706387521 : Rat) / (1 * 2 ^ 288))
def q11EdgeS002G033082P05AtanP5 : Rat := ((954404397625696706069986171332194648186023299762100651278293349318335082880658205812018303643640401 : Rat) / (1 * 2 ^ 360))
def q11EdgeS002G033082P05AtanP6 : Rat := ((59659405057822413661335915762176317818190203431430335284526747707680280426490074256351244293522773625775754786589859681 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS002G033082P05AtanH6_exact : hsum (-q11EdgeS002G033082P05AtanDown ^ 2) 6 0 = q11EdgeS002G033082P05AtanH6 := by
  have hBridge1 : q11EdgeS002G033082P05AtanDown = N3.frac (-7906299159) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7906299159 : Int) * (-7906299159 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (62509566391604107281 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G033082P05AtanDown * q11EdgeS002G033082P05AtanDown) = N3.frac (62509566391604107281) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P05AtanDown ^ 2) = (q11EdgeS002G033082P05AtanDown * q11EdgeS002G033082P05AtanDown) := pow_two q11EdgeS002G033082P05AtanDown
  have hBridge8 : (q11EdgeS002G033082P05AtanDown ^ 2) = N3.frac (62509566391604107281) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082P05AtanDown ^ 2)) = N3.frac (-62509566391604107281) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (62509566391604107281) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G033082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G033082P05AtanH5_exact : hsum (-q11EdgeS002G033082P05AtanDown ^ 2) 5 1 = q11EdgeS002G033082P05AtanH5 := by
  have hBridge1 : q11EdgeS002G033082P05AtanDown = N3.frac (-7906299159) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7906299159 : Int) * (-7906299159 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (62509566391604107281 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G033082P05AtanDown * q11EdgeS002G033082P05AtanDown) = N3.frac (62509566391604107281) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P05AtanDown ^ 2) = (q11EdgeS002G033082P05AtanDown * q11EdgeS002G033082P05AtanDown) := pow_two q11EdgeS002G033082P05AtanDown
  have hBridge8 : (q11EdgeS002G033082P05AtanDown ^ 2) = N3.frac (62509566391604107281) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082P05AtanDown ^ 2)) = N3.frac (-62509566391604107281) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (62509566391604107281) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-62509566391604107281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G033082P05AtanDown ^ 2)) * q11EdgeS002G033082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G033082P05AtanDown ^ 2)) * q11EdgeS002G033082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G033082P05AtanDown ^ 2)) * q11EdgeS002G033082P05AtanH6)) = q11EdgeS002G033082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082P05AtanDown ^ 2) 5 0 q11EdgeS002G033082P05AtanH6 q11EdgeS002G033082P05AtanH5 q11EdgeS002G033082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e32286798b85b77c : q11EdgeS002G033082P05AtanH4 = N3.frac (4671222292185605489557) (((9 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS002G033082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P05AtanH4_exact : hsum (-q11EdgeS002G033082P05AtanDown ^ 2) 4 2 = q11EdgeS002G033082P05AtanH4 := by
  have hBridge1 : q11EdgeS002G033082P05AtanDown = N3.frac (-7906299159) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7906299159 : Int) * (-7906299159 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (62509566391604107281 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G033082P05AtanDown * q11EdgeS002G033082P05AtanDown) = N3.frac (62509566391604107281) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P05AtanDown ^ 2) = (q11EdgeS002G033082P05AtanDown * q11EdgeS002G033082P05AtanDown) := pow_two q11EdgeS002G033082P05AtanDown
  have hBridge8 : (q11EdgeS002G033082P05AtanDown ^ 2) = N3.frac (62509566391604107281) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082P05AtanDown ^ 2)) = N3.frac (-62509566391604107281) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (62509566391604107281) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082P05AtanH4 = N3.frac (4671222292185605489557) (((9 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_e32286798b85b77c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-62509566391604107281 : Int) * (1 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (-5682687853782191571 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G033082P05AtanDown ^ 2)) * q11EdgeS002G033082P05AtanH5) = N3.frac (-5682687853782191571) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 72 : Nat) : Int) + (-5682687853782191571 : Int) * 9) * (((9 * 2 ^ 72 : Nat) : Int) : Int) = (4671222292185605489557 : Int) * 9 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G033082P05AtanDown ^ 2)) * q11EdgeS002G033082P05AtanH5)) = N3.frac (4671222292185605489557) (((9 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (4671222292185605489557 : Int) * ((9 * 2 ^ 72 : Nat) : Int) = (4671222292185605489557 : Int) * ((9 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G033082P05AtanDown ^ 2)) * q11EdgeS002G033082P05AtanH5)) = q11EdgeS002G033082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082P05AtanDown ^ 2) 4 1 q11EdgeS002G033082P05AtanH5 q11EdgeS002G033082P05AtanH4 q11EdgeS002G033082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_36d58230feea53c5 : q11EdgeS002G033082P05AtanH3 = N3.frac (22073637136305820854458703464147366653519125) (((7 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS002G033082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P05AtanH3_exact : hsum (-q11EdgeS002G033082P05AtanDown ^ 2) 3 3 = q11EdgeS002G033082P05AtanH3 := by
  have hBridge1 : q11EdgeS002G033082P05AtanDown = N3.frac (-7906299159) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7906299159 : Int) * (-7906299159 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (62509566391604107281 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G033082P05AtanDown * q11EdgeS002G033082P05AtanDown) = N3.frac (62509566391604107281) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P05AtanDown ^ 2) = (q11EdgeS002G033082P05AtanDown * q11EdgeS002G033082P05AtanDown) := pow_two q11EdgeS002G033082P05AtanDown
  have hBridge8 : (q11EdgeS002G033082P05AtanDown ^ 2) = N3.frac (62509566391604107281) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082P05AtanDown ^ 2)) = N3.frac (-62509566391604107281) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (62509566391604107281) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082P05AtanH3 = N3.frac (22073637136305820854458703464147366653519125) (((7 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_36d58230feea53c5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082P05AtanH4 = N3.frac (4671222292185605489557) (((9 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_e32286798b85b77c
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-62509566391604107281 : Int) * (4671222292185605489557 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (-32444008889257469582430686928713550351613 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((9 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G033082P05AtanDown ^ 2)) * q11EdgeS002G033082P05AtanH4) = N3.frac (-32444008889257469582430686928713550351613) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 144 : Nat) : Int) + (-32444008889257469582430686928713550351613 : Int) * 7) * (((7 * 2 ^ 144 : Nat) : Int) : Int) = (22073637136305820854458703464147366653519125 : Int) * 7 * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G033082P05AtanDown ^ 2)) * q11EdgeS002G033082P05AtanH4)) = N3.frac (22073637136305820854458703464147366653519125) (((7 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (22073637136305820854458703464147366653519125 : Int) * ((7 * 2 ^ 144 : Nat) : Int) = (22073637136305820854458703464147366653519125 : Int) * ((7 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G033082P05AtanDown ^ 2)) * q11EdgeS002G033082P05AtanH4)) = q11EdgeS002G033082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082P05AtanDown ^ 2) 3 2 q11EdgeS002G033082P05AtanH4 q11EdgeS002G033082P05AtanH3 q11EdgeS002G033082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9340a1049182631f : q11EdgeS002G033082P05AtanH2 = N3.frac (730286974249519873534957528743789217991703244880703301866750597127) (((35 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS002G033082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P05AtanH2_exact : hsum (-q11EdgeS002G033082P05AtanDown ^ 2) 2 4 = q11EdgeS002G033082P05AtanH2 := by
  have hBridge1 : q11EdgeS002G033082P05AtanDown = N3.frac (-7906299159) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7906299159 : Int) * (-7906299159 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (62509566391604107281 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G033082P05AtanDown * q11EdgeS002G033082P05AtanDown) = N3.frac (62509566391604107281) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P05AtanDown ^ 2) = (q11EdgeS002G033082P05AtanDown * q11EdgeS002G033082P05AtanDown) := pow_two q11EdgeS002G033082P05AtanDown
  have hBridge8 : (q11EdgeS002G033082P05AtanDown ^ 2) = N3.frac (62509566391604107281) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082P05AtanDown ^ 2)) = N3.frac (-62509566391604107281) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (62509566391604107281) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082P05AtanH2 = N3.frac (730286974249519873534957528743789217991703244880703301866750597127) (((35 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_9340a1049182631f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082P05AtanH3 = N3.frac (22073637136305820854458703464147366653519125) (((7 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_36d58230feea53c5
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-62509566391604107281 : Int) * (22073637136305820854458703464147366653519125 : Int) * (((7 * 2 ^ 216 : Nat) : Int) : Int) = (-1379813486076086670093733008380761648112484584628095382685249125 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((7 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G033082P05AtanDown ^ 2)) * q11EdgeS002G033082P05AtanH3) = N3.frac (-1379813486076086670093733008380761648112484584628095382685249125) (((7 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 216 : Nat) : Int) + (-1379813486076086670093733008380761648112484584628095382685249125 : Int) * 5) * (((35 * 2 ^ 216 : Nat) : Int) : Int) = (730286974249519873534957528743789217991703244880703301866750597127 : Int) * 5 * ((7 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G033082P05AtanDown ^ 2)) * q11EdgeS002G033082P05AtanH3)) = N3.frac (730286974249519873534957528743789217991703244880703301866750597127) (((35 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (730286974249519873534957528743789217991703244880703301866750597127 : Int) * ((35 * 2 ^ 216 : Nat) : Int) = (730286974249519873534957528743789217991703244880703301866750597127 : Int) * ((35 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G033082P05AtanDown ^ 2)) * q11EdgeS002G033082P05AtanH3)) = q11EdgeS002G033082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082P05AtanDown ^ 2) 2 3 q11EdgeS002G033082P05AtanH3 q11EdgeS002G033082P05AtanH2 q11EdgeS002G033082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c1197cf42fd72634 : q11EdgeS002G033082P05AtanH1 = N3.frac (17269363508037210350599465847232533853509658571337694496264330232677759759580090588511899) (((105 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS002G033082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P05AtanH1_exact : hsum (-q11EdgeS002G033082P05AtanDown ^ 2) 1 5 = q11EdgeS002G033082P05AtanH1 := by
  have hBridge1 : q11EdgeS002G033082P05AtanDown = N3.frac (-7906299159) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7906299159 : Int) * (-7906299159 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (62509566391604107281 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G033082P05AtanDown * q11EdgeS002G033082P05AtanDown) = N3.frac (62509566391604107281) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P05AtanDown ^ 2) = (q11EdgeS002G033082P05AtanDown * q11EdgeS002G033082P05AtanDown) := pow_two q11EdgeS002G033082P05AtanDown
  have hBridge8 : (q11EdgeS002G033082P05AtanDown ^ 2) = N3.frac (62509566391604107281) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082P05AtanDown ^ 2)) = N3.frac (-62509566391604107281) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (62509566391604107281) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082P05AtanH1 = N3.frac (17269363508037210350599465847232533853509658571337694496264330232677759759580090588511899) (((105 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_c1197cf42fd72634
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082P05AtanH2 = N3.frac (730286974249519873534957528743789217991703244880703301866750597127) (((35 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_9340a1049182631f
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-62509566391604107281 : Int) * (730286974249519873534957528743789217991703244880703301866750597127 : Int) * (((35 * 2 ^ 288 : Nat) : Int) : Int) = (-45649922101774041612970945968731850002102235523158538050636319527607545286192518381687 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((35 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G033082P05AtanDown ^ 2)) * q11EdgeS002G033082P05AtanH2) = N3.frac (-45649922101774041612970945968731850002102235523158538050636319527607545286192518381687) (((35 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 288 : Nat) : Int) + (-45649922101774041612970945968731850002102235523158538050636319527607545286192518381687 : Int) * 3) * (((105 * 2 ^ 288 : Nat) : Int) : Int) = (17269363508037210350599465847232533853509658571337694496264330232677759759580090588511899 : Int) * 3 * ((35 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G033082P05AtanDown ^ 2)) * q11EdgeS002G033082P05AtanH2)) = N3.frac (17269363508037210350599465847232533853509658571337694496264330232677759759580090588511899) (((105 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (17269363508037210350599465847232533853509658571337694496264330232677759759580090588511899 : Int) * ((105 * 2 ^ 288 : Nat) : Int) = (17269363508037210350599465847232533853509658571337694496264330232677759759580090588511899 : Int) * ((105 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G033082P05AtanDown ^ 2)) * q11EdgeS002G033082P05AtanH2)) = q11EdgeS002G033082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082P05AtanDown ^ 2) 1 4 q11EdgeS002G033082P05AtanH2 q11EdgeS002G033082P05AtanH1 q11EdgeS002G033082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_67175125805dddb0 : q11EdgeS002G033082P05AtanH0 = N3.frac (81839156922168697239217597328353981011960842185715942142774557466520760608813039211322161625246522565404045287) (((35 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS002G033082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P05AtanH0_exact : hsum (-q11EdgeS002G033082P05AtanDown ^ 2) 0 6 = q11EdgeS002G033082P05AtanH0 := by
  have hBridge1 : q11EdgeS002G033082P05AtanDown = N3.frac (-7906299159) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7906299159 : Int) * (-7906299159 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (62509566391604107281 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G033082P05AtanDown * q11EdgeS002G033082P05AtanDown) = N3.frac (62509566391604107281) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P05AtanDown ^ 2) = (q11EdgeS002G033082P05AtanDown * q11EdgeS002G033082P05AtanDown) := pow_two q11EdgeS002G033082P05AtanDown
  have hBridge8 : (q11EdgeS002G033082P05AtanDown ^ 2) = N3.frac (62509566391604107281) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082P05AtanDown ^ 2)) = N3.frac (-62509566391604107281) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (62509566391604107281) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082P05AtanH0 = N3.frac (81839156922168697239217597328353981011960842185715942142774557466520760608813039211322161625246522565404045287) (((35 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_67175125805dddb0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082P05AtanH1 = N3.frac (17269363508037210350599465847232533853509658571337694496264330232677759759580090588511899) (((105 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_c1197cf42fd72634
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-62509566391604107281 : Int) * (17269363508037210350599465847232533853509658571337694496264330232677759759580090588511899 : Int) * (((35 * 2 ^ 360 : Nat) : Int) : Int) = (-359833474915465736914223559272814946188047026075253331980626537106555270198256309907303318220382040713678873 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((105 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G033082P05AtanDown ^ 2)) * q11EdgeS002G033082P05AtanH1) = N3.frac (-359833474915465736914223559272814946188047026075253331980626537106555270198256309907303318220382040713678873) (((35 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 360 : Nat) : Int) + (-359833474915465736914223559272814946188047026075253331980626537106555270198256309907303318220382040713678873 : Int) * 1) * (((35 * 2 ^ 360 : Nat) : Int) : Int) = (81839156922168697239217597328353981011960842185715942142774557466520760608813039211322161625246522565404045287 : Int) * 1 * ((35 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G033082P05AtanDown ^ 2)) * q11EdgeS002G033082P05AtanH1)) = N3.frac (81839156922168697239217597328353981011960842185715942142774557466520760608813039211322161625246522565404045287) (((35 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (81839156922168697239217597328353981011960842185715942142774557466520760608813039211322161625246522565404045287 : Int) * ((35 * 2 ^ 360 : Nat) : Int) = (81839156922168697239217597328353981011960842185715942142774557466520760608813039211322161625246522565404045287 : Int) * ((35 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G033082P05AtanDown ^ 2)) * q11EdgeS002G033082P05AtanH1)) = q11EdgeS002G033082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082P05AtanDown ^ 2) 0 5 q11EdgeS002G033082P05AtanH1 q11EdgeS002G033082P05AtanH0 q11EdgeS002G033082P05AtanH1_exact hBridge33
theorem q11EdgeS002G033082P05AtanP0_exact : (q11EdgeS002G033082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G033082P05AtanP0 := by
  have hBridge1 : q11EdgeS002G033082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G033082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5092ddc848aaff2e : q11EdgeS002G033082P05AtanP1 = N3.frac (62509566391604107281) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS002G033082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P05AtanP1_exact : (q11EdgeS002G033082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G033082P05AtanP1 := by
  have hBridge1 : q11EdgeS002G033082P05AtanP1 = N3.frac (62509566391604107281) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_5092ddc848aaff2e
  have hBridge2 : q11EdgeS002G033082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G033082P05AtanDown = N3.frac (-7906299159) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7906299159 : Int) * (-7906299159 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (62509566391604107281 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G033082P05AtanDown * q11EdgeS002G033082P05AtanDown) = N3.frac (62509566391604107281) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P05AtanDown ^ 2) = (q11EdgeS002G033082P05AtanDown * q11EdgeS002G033082P05AtanDown) := pow_two q11EdgeS002G033082P05AtanDown
  have hBridge10 : (q11EdgeS002G033082P05AtanDown ^ 2) = N3.frac (62509566391604107281) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (62509566391604107281 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (62509566391604107281 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082P05AtanP0 * (q11EdgeS002G033082P05AtanDown ^ 2)) = N3.frac (62509566391604107281) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (62509566391604107281 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (62509566391604107281 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082P05AtanP0 * (q11EdgeS002G033082P05AtanDown ^ 2)) = q11EdgeS002G033082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P05AtanDown ^ 2) 0 q11EdgeS002G033082P05AtanP0 q11EdgeS002G033082P05AtanP1 q11EdgeS002G033082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f5ac0f4d5d7630f4 : q11EdgeS002G033082P05AtanP2 = N3.frac (3907445890466361733259276931348957212961) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS002G033082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P05AtanP2_exact : (q11EdgeS002G033082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G033082P05AtanP2 := by
  have hBridge1 : q11EdgeS002G033082P05AtanP2 = N3.frac (3907445890466361733259276931348957212961) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_f5ac0f4d5d7630f4
  have hBridge2 : q11EdgeS002G033082P05AtanP1 = N3.frac (62509566391604107281) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_5092ddc848aaff2e
  have hBridge3 : q11EdgeS002G033082P05AtanDown = N3.frac (-7906299159) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7906299159 : Int) * (-7906299159 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (62509566391604107281 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G033082P05AtanDown * q11EdgeS002G033082P05AtanDown) = N3.frac (62509566391604107281) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P05AtanDown ^ 2) = (q11EdgeS002G033082P05AtanDown * q11EdgeS002G033082P05AtanDown) := pow_two q11EdgeS002G033082P05AtanDown
  have hBridge10 : (q11EdgeS002G033082P05AtanDown ^ 2) = N3.frac (62509566391604107281) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (62509566391604107281 : Int) * (62509566391604107281 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (3907445890466361733259276931348957212961 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082P05AtanP1 * (q11EdgeS002G033082P05AtanDown ^ 2)) = N3.frac (3907445890466361733259276931348957212961) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3907445890466361733259276931348957212961 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (3907445890466361733259276931348957212961 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082P05AtanP1 * (q11EdgeS002G033082P05AtanDown ^ 2)) = q11EdgeS002G033082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P05AtanDown ^ 2) 1 q11EdgeS002G033082P05AtanP1 q11EdgeS002G033082P05AtanP2 q11EdgeS002G033082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f6bbbaea40e1ea2c : q11EdgeS002G033082P05AtanP3 = N3.frac (244252748311707669229936861765454099147227197397858207669041) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS002G033082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P05AtanP3_exact : (q11EdgeS002G033082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G033082P05AtanP3 := by
  have hBridge1 : q11EdgeS002G033082P05AtanP3 = N3.frac (244252748311707669229936861765454099147227197397858207669041) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_f6bbbaea40e1ea2c
  have hBridge2 : q11EdgeS002G033082P05AtanP2 = N3.frac (3907445890466361733259276931348957212961) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_f5ac0f4d5d7630f4
  have hBridge3 : q11EdgeS002G033082P05AtanDown = N3.frac (-7906299159) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7906299159 : Int) * (-7906299159 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (62509566391604107281 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G033082P05AtanDown * q11EdgeS002G033082P05AtanDown) = N3.frac (62509566391604107281) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P05AtanDown ^ 2) = (q11EdgeS002G033082P05AtanDown * q11EdgeS002G033082P05AtanDown) := pow_two q11EdgeS002G033082P05AtanDown
  have hBridge10 : (q11EdgeS002G033082P05AtanDown ^ 2) = N3.frac (62509566391604107281) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3907445890466361733259276931348957212961 : Int) * (62509566391604107281 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (244252748311707669229936861765454099147227197397858207669041 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082P05AtanP2 * (q11EdgeS002G033082P05AtanDown ^ 2)) = N3.frac (244252748311707669229936861765454099147227197397858207669041) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (244252748311707669229936861765454099147227197397858207669041 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (244252748311707669229936861765454099147227197397858207669041 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082P05AtanP2 * (q11EdgeS002G033082P05AtanDown ^ 2)) = q11EdgeS002G033082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P05AtanDown ^ 2) 2 q11EdgeS002G033082P05AtanP2 q11EdgeS002G033082P05AtanP3 q11EdgeS002G033082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7478c951fa07de19 : q11EdgeS002G033082P05AtanP4 = N3.frac (15268133386922458575971969165791187002269496314868415914401454141859508706387521) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS002G033082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P05AtanP4_exact : (q11EdgeS002G033082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G033082P05AtanP4 := by
  have hBridge1 : q11EdgeS002G033082P05AtanP4 = N3.frac (15268133386922458575971969165791187002269496314868415914401454141859508706387521) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_7478c951fa07de19
  have hBridge2 : q11EdgeS002G033082P05AtanP3 = N3.frac (244252748311707669229936861765454099147227197397858207669041) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_f6bbbaea40e1ea2c
  have hBridge3 : q11EdgeS002G033082P05AtanDown = N3.frac (-7906299159) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7906299159 : Int) * (-7906299159 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (62509566391604107281 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G033082P05AtanDown * q11EdgeS002G033082P05AtanDown) = N3.frac (62509566391604107281) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P05AtanDown ^ 2) = (q11EdgeS002G033082P05AtanDown * q11EdgeS002G033082P05AtanDown) := pow_two q11EdgeS002G033082P05AtanDown
  have hBridge10 : (q11EdgeS002G033082P05AtanDown ^ 2) = N3.frac (62509566391604107281) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (244252748311707669229936861765454099147227197397858207669041 : Int) * (62509566391604107281 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (15268133386922458575971969165791187002269496314868415914401454141859508706387521 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082P05AtanP3 * (q11EdgeS002G033082P05AtanDown ^ 2)) = N3.frac (15268133386922458575971969165791187002269496314868415914401454141859508706387521) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15268133386922458575971969165791187002269496314868415914401454141859508706387521 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (15268133386922458575971969165791187002269496314868415914401454141859508706387521 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082P05AtanP3 * (q11EdgeS002G033082P05AtanDown ^ 2)) = q11EdgeS002G033082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P05AtanDown ^ 2) 3 q11EdgeS002G033082P05AtanP3 q11EdgeS002G033082P05AtanP4 q11EdgeS002G033082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_09494889fb27cc79 : q11EdgeS002G033082P05AtanP5 = N3.frac (954404397625696706069986171332194648186023299762100651278293349318335082880658205812018303643640401) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS002G033082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P05AtanP5_exact : (q11EdgeS002G033082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G033082P05AtanP5 := by
  have hBridge1 : q11EdgeS002G033082P05AtanP5 = N3.frac (954404397625696706069986171332194648186023299762100651278293349318335082880658205812018303643640401) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_09494889fb27cc79
  have hBridge2 : q11EdgeS002G033082P05AtanP4 = N3.frac (15268133386922458575971969165791187002269496314868415914401454141859508706387521) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_7478c951fa07de19
  have hBridge3 : q11EdgeS002G033082P05AtanDown = N3.frac (-7906299159) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7906299159 : Int) * (-7906299159 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (62509566391604107281 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G033082P05AtanDown * q11EdgeS002G033082P05AtanDown) = N3.frac (62509566391604107281) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P05AtanDown ^ 2) = (q11EdgeS002G033082P05AtanDown * q11EdgeS002G033082P05AtanDown) := pow_two q11EdgeS002G033082P05AtanDown
  have hBridge10 : (q11EdgeS002G033082P05AtanDown ^ 2) = N3.frac (62509566391604107281) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15268133386922458575971969165791187002269496314868415914401454141859508706387521 : Int) * (62509566391604107281 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (954404397625696706069986171332194648186023299762100651278293349318335082880658205812018303643640401 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082P05AtanP4 * (q11EdgeS002G033082P05AtanDown ^ 2)) = N3.frac (954404397625696706069986171332194648186023299762100651278293349318335082880658205812018303643640401) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (954404397625696706069986171332194648186023299762100651278293349318335082880658205812018303643640401 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (954404397625696706069986171332194648186023299762100651278293349318335082880658205812018303643640401 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082P05AtanP4 * (q11EdgeS002G033082P05AtanDown ^ 2)) = q11EdgeS002G033082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P05AtanDown ^ 2) 4 q11EdgeS002G033082P05AtanP4 q11EdgeS002G033082P05AtanP5 q11EdgeS002G033082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0101c8ecf524e339 : q11EdgeS002G033082P05AtanP6 = N3.frac (59659405057822413661335915762176317818190203431430335284526747707680280426490074256351244293522773625775754786589859681) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS002G033082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P05AtanP6_exact : (q11EdgeS002G033082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G033082P05AtanP6 := by
  have hBridge1 : q11EdgeS002G033082P05AtanP6 = N3.frac (59659405057822413661335915762176317818190203431430335284526747707680280426490074256351244293522773625775754786589859681) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_0101c8ecf524e339
  have hBridge2 : q11EdgeS002G033082P05AtanP5 = N3.frac (954404397625696706069986171332194648186023299762100651278293349318335082880658205812018303643640401) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_09494889fb27cc79
  have hBridge3 : q11EdgeS002G033082P05AtanDown = N3.frac (-7906299159) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7906299159 : Int) * (-7906299159 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (62509566391604107281 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G033082P05AtanDown * q11EdgeS002G033082P05AtanDown) = N3.frac (62509566391604107281) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P05AtanDown ^ 2) = (q11EdgeS002G033082P05AtanDown * q11EdgeS002G033082P05AtanDown) := pow_two q11EdgeS002G033082P05AtanDown
  have hBridge10 : (q11EdgeS002G033082P05AtanDown ^ 2) = N3.frac (62509566391604107281) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (954404397625696706069986171332194648186023299762100651278293349318335082880658205812018303643640401 : Int) * (62509566391604107281 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (59659405057822413661335915762176317818190203431430335284526747707680280426490074256351244293522773625775754786589859681 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082P05AtanP5 * (q11EdgeS002G033082P05AtanDown ^ 2)) = N3.frac (59659405057822413661335915762176317818190203431430335284526747707680280426490074256351244293522773625775754786589859681) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (59659405057822413661335915762176317818190203431430335284526747707680280426490074256351244293522773625775754786589859681 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (59659405057822413661335915762176317818190203431430335284526747707680280426490074256351244293522773625775754786589859681 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082P05AtanP5 * (q11EdgeS002G033082P05AtanDown ^ 2)) = q11EdgeS002G033082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P05AtanDown ^ 2) 5 q11EdgeS002G033082P05AtanP5 q11EdgeS002G033082P05AtanP6 q11EdgeS002G033082P05AtanP5_exact hBridge19
def q11EdgeS002G033082P05AtanSeries : QI := ⟨((-39722578326527729838748913325905926770183234115287954397209905656402926108871017646186632663246429114064700169598814894893276221577897906918149 : Rat) / (455 * 2 ^ 468)), ((-39722578326179320703760213516943744238424469081431762505465469560795384126998107827895363764146593407848700506791699368490990171037184814886139 : Rat) / (455 * 2 ^ 468))⟩
def q11EdgeS002G033082P05AtanShifted : QI := ⟨((4313488770753673876874460182850098737210681099869964826184773561290947438830369197983536529854988022983003809783124339138500494301660567062829706228446686731 : Rat) / (43392181396484375 * 2 ^ 468)), ((4313488770786900761304606623674048903573977083807225132783774834744034419100434366111422682053500916315410063631482463863536961036499258877585043025967026677 : Rat) / (43392181396484375 * 2 ^ 468))⟩
def q11EdgeS002G033082P05AtanPositive : QI := ⟨((47634570951673268064580353630562816185573850659957222807606740775136226484555259540424613712996792749598180546678087425236963388664262668120499619742772260363 : Rat) / (43392181396484375 * 2 ^ 468)), ((47634570951706494949175855881164016919537117810189004145771195458145678323539363728866095303241103670487295264563826761127073329064526915415134078410802434549 : Rat) / (43392181396484375 * 2 ^ 468))⟩
def q11EdgeS002G033082P05AtanValue : QI := ⟨((1583698955483 : Rat) / 1099511627776), ((791849477743 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_86a68a1dd647d54d : q11EdgeS002G033082P05AtanSeries.lo = N3.frac (-39722578326527729838748913325905926770183234115287954397209905656402926108871017646186632663246429114064700169598814894893276221577897906918149) (((455 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G033082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f348939db2a299bd : q11EdgeS002G033082P05AtanSeries.hi = N3.frac (-39722578326179320703760213516943744238424469081431762505465469560795384126998107827895363764146593407848700506791699368490990171037184814886139) (((455 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G033082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P05AtanSeries_exact : atser q11EdgeS002G033082P05AtanRatio = q11EdgeS002G033082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G033082P05AtanRatio q11EdgeS002G033082P05AtanDown q11EdgeS002G033082P05AtanUp q11EdgeS002G033082P05AtanH0 q11EdgeS002G033082P05AtanP6 q11EdgeS002G033082P05AtanSeries
    q11EdgeS002G033082P05AtanDown_exact q11EdgeS002G033082P05AtanUp_exact q11EdgeS002G033082P05AtanH0_exact q11EdgeS002G033082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082P05AtanDown = N3.frac (-7906299159) (68719476736) := rfl
  have hBridge5 : q11EdgeS002G033082P05AtanUp = N3.frac (-126500786543) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G033082P05AtanH0 = N3.frac (81839156922168697239217597328353981011960842185715942142774557466520760608813039211322161625246522565404045287) (((35 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_67175125805dddb0
  have hBridge7 : q11EdgeS002G033082P05AtanP6 = N3.frac (59659405057822413661335915762176317818190203431430335284526747707680280426490074256351244293522773625775754786589859681) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_0101c8ecf524e339
  have hInt8 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-7906299159 : Int) * 1 < (0 : Int) * 68719476736 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7906299158 rfl
  have hBridge11 : q11EdgeS002G033082P05AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((35 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (-7906299159 : Int) * (81839156922168697239217597328353981011960842185715942142774557466520760608813039211322161625246522565404045287 : Int) * (((35 * 2 ^ 396 : Nat) : Int) : Int) = (-647044857547011399438551711575165726929167975513857675176311141624150260257498859904710429735748654526528525747806013633 : Int) * 68719476736 * ((35 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G033082P05AtanDown * q11EdgeS002G033082P05AtanH0) = N3.frac (-647044857547011399438551711575165726929167975513857675176311141624150260257498859904710429735748654526528525747806013633) (((35 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G033082P05AtanDown) = N3.frac (7906299159) (68719476736) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-7906299159) (68719476736))
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (7906299159 : Int) * (59659405057822413661335915762176317818190203431430335284526747707680280426490074256351244293522773625775754786589859681 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (471685104035101695501970261606989465575673920291956574027141851114237778976842635414837393166482654264818230791805632073818308279 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G033082P05AtanDown) * q11EdgeS002G033082P05AtanP6) = N3.frac (471685104035101695501970261606989465575673920291956574027141851114237778976842635414837393166482654264818230791805632073818308279) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (471685104035101695501970261606989465575673920291956574027141851114237778976842635414837393166482654264818230791805632073818308279 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (471685104035101695501970261606989465575673920291956574027141851114237778976842635414837393166482654264818230791805632073818308279 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G033082P05AtanDown) * q11EdgeS002G033082P05AtanP6) / (13 : Rat)) = N3.frac (471685104035101695501970261606989465575673920291956574027141851114237778976842635414837393166482654264818230791805632073818308279) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((35 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((455 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt33 : ((-647044857547011399438551711575165726929167975513857675176311141624150260257498859904710429735748654526528525747806013633 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (471685104035101695501970261606989465575673920291956574027141851114237778976842635414837393166482654264818230791805632073818308279 : Int) * ((35 * 2 ^ 396 : Nat) : Int)) * (((455 * 2 ^ 468 : Nat) : Int) : Int) = (-39722578326527729838748913325905926770183234115287954397209905656402926108871017646186632663246429114064700169598814894893276221577897906918149 : Int) * ((35 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G033082P05AtanDown * q11EdgeS002G033082P05AtanH0) - (((-q11EdgeS002G033082P05AtanDown) * q11EdgeS002G033082P05AtanP6) / (13 : Rat))) = N3.frac (-39722578326527729838748913325905926770183234115287954397209905656402926108871017646186632663246429114064700169598814894893276221577897906918149) (((455 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((35 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt36 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((455 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt38 : ((-647044857547011399438551711575165726929167975513857675176311141624150260257498859904710429735748654526528525747806013633 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (471685104035101695501970261606989465575673920291956574027141851114237778976842635414837393166482654264818230791805632073818308279 : Int) * ((35 * 2 ^ 396 : Nat) : Int)) * (((455 * 2 ^ 468 : Nat) : Int) : Int) = (-39722578326494711881466456207220788851870744852697657222789468696221026179293021001658253678767390496543046383800277618737849827332730625338619 : Int) * ((35 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G033082P05AtanDown * q11EdgeS002G033082P05AtanH0) + (((-q11EdgeS002G033082P05AtanDown) * q11EdgeS002G033082P05AtanP6) / (13 : Rat))) = N3.frac (-39722578326494711881466456207220788851870744852697657222789468696221026179293021001658253678767390496543046383800277618737849827332730625338619) (((455 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-126500786543 : Int) * 68719476736 - (-7906299159 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge44 : (q11EdgeS002G033082P05AtanUp - q11EdgeS002G033082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((455 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((455 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt48 : ((-39722578326494711881466456207220788851870744852697657222789468696221026179293021001658253678767390496543046383800277618737849827332730625338619 : Int) * 1099511627776 + (1 : Int) * ((455 * 2 ^ 468 : Nat) : Int)) * (((455 * 2 ^ 468 : Nat) : Int) : Int) = (-39722578326179320703760213516943744238424469081431762505465469560795384126998107827895363764146593407848700506791699368490990171037184814886139 : Int) * ((455 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G033082P05AtanDown * q11EdgeS002G033082P05AtanH0) + (((-q11EdgeS002G033082P05AtanDown) * q11EdgeS002G033082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G033082P05AtanUp - q11EdgeS002G033082P05AtanDown)) = N3.frac (-39722578326179320703760213516943744238424469081431762505465469560795384126998107827895363764146593407848700506791699368490990171037184814886139) (((455 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G033082P05AtanSeries.lo = N3.frac (-39722578326527729838748913325905926770183234115287954397209905656402926108871017646186632663246429114064700169598814894893276221577897906918149) (((455 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_86a68a1dd647d54d
  have hBridge53 : q11EdgeS002G033082P05AtanSeries.hi = N3.frac (-39722578326179320703760213516943744238424469081431762505465469560795384126998107827895363764146593407848700506791699368490990171037184814886139) (((455 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f348939db2a299bd
  have hInt54 : (((455 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt55 : (((455 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt56 : (-39722578326527729838748913325905926770183234115287954397209905656402926108871017646186632663246429114064700169598814894893276221577897906918149 : Int) * ((455 * 2 ^ 468 : Nat) : Int) = (-39722578326527729838748913325905926770183234115287954397209905656402926108871017646186632663246429114064700169598814894893276221577897906918149 : Int) * ((455 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G033082P05AtanDown * q11EdgeS002G033082P05AtanH0) - (((-q11EdgeS002G033082P05AtanDown) * q11EdgeS002G033082P05AtanP6) / (13 : Rat))) = q11EdgeS002G033082P05AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((455 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt59 : (((455 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt60 : (-39722578326179320703760213516943744238424469081431762505465469560795384126998107827895363764146593407848700506791699368490990171037184814886139 : Int) * ((455 * 2 ^ 468 : Nat) : Int) = (-39722578326179320703760213516943744238424469081431762505465469560795384126998107827895363764146593407848700506791699368490990171037184814886139 : Int) * ((455 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G033082P05AtanDown * q11EdgeS002G033082P05AtanH0) + (((-q11EdgeS002G033082P05AtanDown) * q11EdgeS002G033082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G033082P05AtanUp - q11EdgeS002G033082P05AtanDown)) = q11EdgeS002G033082P05AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_aa794f5fc8dfab5c : q11EdgeS002G033082P05AtanShifted.lo = N3.frac (4313488770753673876874460182850098737210681099869964826184773561290947438830369197983536529854988022983003809783124339138500494301660567062829706228446686731) (((43392181396484375 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G033082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a73428e3d954d9f2 : q11EdgeS002G033082P05AtanShifted.hi = N3.frac (4313488770786900761304606623674048903573977083807225132783774834744034419100434366111422682053500916315410063631482463863536961036499258877585043025967026677) (((43392181396484375 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G033082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P05AtanShifted_exact : atanS q11EdgeS002G033082P05AtanReduced = q11EdgeS002G033082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G033082P05AtanReduced q11EdgeS002G033082P05AtanRatio q11EdgeS002G033082P05AtanIndex q11EdgeS002G033082P05AtanSeries q11EdgeS002G033082P05AtanShifted
    q11EdgeS002G033082P05AtanIndex_exact q11EdgeS002G033082P05AtanRatio_exact q11EdgeS002G033082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G033082P05AtanSeries.lo = N3.frac (-39722578326527729838748913325905926770183234115287954397209905656402926108871017646186632663246429114064700169598814894893276221577897906918149) (((455 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_86a68a1dd647d54d
  have hBridge9 : q11EdgeS002G033082P05AtanSeries.hi = N3.frac (-39722578326179320703760213516943744238424469081431762505465469560795384126998107827895363764146593407848700506791699368490990171037184814886139) (((455 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f348939db2a299bd
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((455 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt12 : (((43392181396484375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt13 : ((244978663126864154172 : Int) * ((455 * 2 ^ 468 : Nat) : Int) + (-39722578326527729838748913325905926770183234115287954397209905656402926108871017646186632663246429114064700169598814894893276221577897906918149 : Int) * 1000000000000000000000) * (((43392181396484375 * 2 ^ 468 : Nat) : Int) : Int) = (4313488770753673876874460182850098737210681099869964826184773561290947438830369197983536529854988022983003809783124339138500494301660567062829706228446686731 : Int) * 1000000000000000000000 * ((455 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G033082P05AtanSeries.lo) = N3.frac (4313488770753673876874460182850098737210681099869964826184773561290947438830369197983536529854988022983003809783124339138500494301660567062829706228446686731) (((43392181396484375 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((455 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt17 : (((43392181396484375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt18 : ((244978663126864154174 : Int) * ((455 * 2 ^ 468 : Nat) : Int) + (-39722578326179320703760213516943744238424469081431762505465469560795384126998107827895363764146593407848700506791699368490990171037184814886139 : Int) * 1000000000000000000000) * (((43392181396484375 * 2 ^ 468 : Nat) : Int) : Int) = (4313488770786900761304606623674048903573977083807225132783774834744034419100434366111422682053500916315410063631482463863536961036499258877585043025967026677 : Int) * 1000000000000000000000 * ((455 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G033082P05AtanSeries.hi) = N3.frac (4313488770786900761304606623674048903573977083807225132783774834744034419100434366111422682053500916315410063631482463863536961036499258877585043025967026677) (((43392181396484375 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G033082P05AtanShifted.lo = N3.frac (4313488770753673876874460182850098737210681099869964826184773561290947438830369197983536529854988022983003809783124339138500494301660567062829706228446686731) (((43392181396484375 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_aa794f5fc8dfab5c
  have hBridge21 : q11EdgeS002G033082P05AtanShifted.hi = N3.frac (4313488770786900761304606623674048903573977083807225132783774834744034419100434366111422682053500916315410063631482463863536961036499258877585043025967026677) (((43392181396484375 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a73428e3d954d9f2
  have hInt22 : (((43392181396484375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt23 : (((43392181396484375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt24 : (4313488770753673876874460182850098737210681099869964826184773561290947438830369197983536529854988022983003809783124339138500494301660567062829706228446686731 : Int) * ((43392181396484375 * 2 ^ 468 : Nat) : Int) = (4313488770753673876874460182850098737210681099869964826184773561290947438830369197983536529854988022983003809783124339138500494301660567062829706228446686731 : Int) * ((43392181396484375 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G033082P05AtanSeries.lo) = q11EdgeS002G033082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((43392181396484375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt27 : (((43392181396484375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt28 : (4313488770786900761304606623674048903573977083807225132783774834744034419100434366111422682053500916315410063631482463863536961036499258877585043025967026677 : Int) * ((43392181396484375 * 2 ^ 468 : Nat) : Int) = (4313488770786900761304606623674048903573977083807225132783774834744034419100434366111422682053500916315410063631482463863536961036499258877585043025967026677 : Int) * ((43392181396484375 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G033082P05AtanSeries.hi) = q11EdgeS002G033082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G033082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_51da2f0d8b8c54a7 : q11EdgeS002G033082P05AtanPositive.lo = N3.frac (47634570951673268064580353630562816185573850659957222807606740775136226484555259540424613712996792749598180546678087425236963388664262668120499619742772260363) (((43392181396484375 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G033082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_239169ab6b71337a : q11EdgeS002G033082P05AtanPositive.hi = N3.frac (47634570951706494949175855881164016919537117810189004145771195458145678323539363728866095303241103670487295264563826761127073329064526915415134078410802434549) (((43392181396484375 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G033082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P05AtanPositive_exact : atanP q11EdgeS002G033082P05AtanMagnitude = q11EdgeS002G033082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G033082P05AtanMagnitude q11EdgeS002G033082P05AtanReduced q11EdgeS002G033082P05AtanShifted q11EdgeS002G033082P05AtanPositive
    q11EdgeS002G033082P05AtanReduced_exact q11EdgeS002G033082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082P05AtanMagnitude = N3.frac (29060198014450651) (3811977832031250) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3811977832031250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3811977832031249 rfl
  have hInt7 : (1 : Int) * 3811977832031250 < (29060198014450651 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25248220182419400 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G033082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G033082P05AtanShifted.lo = N3.frac (4313488770753673876874460182850098737210681099869964826184773561290947438830369197983536529854988022983003809783124339138500494301660567062829706228446686731) (((43392181396484375 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_aa794f5fc8dfab5c
  have hBridge24 : q11EdgeS002G033082P05AtanShifted.hi = N3.frac (4313488770786900761304606623674048903573977083807225132783774834744034419100434366111422682053500916315410063631482463863536961036499258877585043025967026677) (((43392181396484375 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a73428e3d954d9f2
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((43392181396484375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt32 : (((43392181396484375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt33 : ((157079632679489661923 : Int) * ((43392181396484375 * 2 ^ 468 : Nat) : Int) - (4313488770786900761304606623674048903573977083807225132783774834744034419100434366111422682053500916315410063631482463863536961036499258877585043025967026677 : Int) * 100000000000000000000) * (((43392181396484375 * 2 ^ 468 : Nat) : Int) : Int) = (47634570951673268064580353630562816185573850659957222807606740775136226484555259540424613712996792749598180546678087425236963388664262668120499619742772260363 : Int) * 100000000000000000000 * ((43392181396484375 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G033082P05AtanShifted.hi) = N3.frac (47634570951673268064580353630562816185573850659957222807606740775136226484555259540424613712996792749598180546678087425236963388664262668120499619742772260363) (((43392181396484375 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((43392181396484375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt42 : (((43392181396484375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt43 : ((314159265358979323847 : Int) * ((43392181396484375 * 2 ^ 468 : Nat) : Int) - (4313488770753673876874460182850098737210681099869964826184773561290947438830369197983536529854988022983003809783124339138500494301660567062829706228446686731 : Int) * 200000000000000000000) * (((43392181396484375 * 2 ^ 468 : Nat) : Int) : Int) = (47634570951706494949175855881164016919537117810189004145771195458145678323539363728866095303241103670487295264563826761127073329064526915415134078410802434549 : Int) * 200000000000000000000 * ((43392181396484375 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G033082P05AtanShifted.lo) = N3.frac (47634570951706494949175855881164016919537117810189004145771195458145678323539363728866095303241103670487295264563826761127073329064526915415134078410802434549) (((43392181396484375 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G033082P05AtanPositive.lo = N3.frac (47634570951673268064580353630562816185573850659957222807606740775136226484555259540424613712996792749598180546678087425236963388664262668120499619742772260363) (((43392181396484375 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_51da2f0d8b8c54a7
  have hBridge46 : q11EdgeS002G033082P05AtanPositive.hi = N3.frac (47634570951706494949175855881164016919537117810189004145771195458145678323539363728866095303241103670487295264563826761127073329064526915415134078410802434549) (((43392181396484375 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_239169ab6b71337a
  have hInt47 : (((43392181396484375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt48 : (((43392181396484375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt49 : (47634570951673268064580353630562816185573850659957222807606740775136226484555259540424613712996792749598180546678087425236963388664262668120499619742772260363 : Int) * ((43392181396484375 * 2 ^ 468 : Nat) : Int) = (47634570951673268064580353630562816185573850659957222807606740775136226484555259540424613712996792749598180546678087425236963388664262668120499619742772260363 : Int) * ((43392181396484375 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G033082P05AtanShifted.hi) = q11EdgeS002G033082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((43392181396484375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt52 : (((43392181396484375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt53 : (47634570951706494949175855881164016919537117810189004145771195458145678323539363728866095303241103670487295264563826761127073329064526915415134078410802434549 : Int) * ((43392181396484375 * 2 ^ 468 : Nat) : Int) = (47634570951706494949175855881164016919537117810189004145771195458145678323539363728866095303241103670487295264563826761127073329064526915415134078410802434549 : Int) * ((43392181396484375 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G033082P05AtanShifted.lo) = q11EdgeS002G033082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G033082P05AtanValue_exact : atanI q11EdgeS002G033082P05AtanArgument = q11EdgeS002G033082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G033082P05AtanArgument q11EdgeS002G033082P05AtanMagnitude q11EdgeS002G033082P05AtanPositive q11EdgeS002G033082P05AtanValue
    q11EdgeS002G033082P05AtanMagnitude_exact q11EdgeS002G033082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082P05AtanArgument = N3.frac (29060198014450651) (3811977832031250) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3811977832031250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3811977832031249 rfl
  have hInt7 : (0 : Int) * 3811977832031250 ≤ (29060198014450651 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29060198014450651 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G033082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G033082P05AtanPositive.lo = N3.frac (47634570951673268064580353630562816185573850659957222807606740775136226484555259540424613712996792749598180546678087425236963388664262668120499619742772260363) (((43392181396484375 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_51da2f0d8b8c54a7
  have hBridge10 : q11EdgeS002G033082P05AtanPositive.hi = N3.frac (47634570951706494949175855881164016919537117810189004145771195458145678323539363728866095303241103670487295264563826761127073329064526915415134078410802434549) (((43392181396484375 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_239169ab6b71337a
  have hInt11 : 0 < ((43392181396484375 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 43392181396484375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt12 : (1583698955483 : Int) * ((43392181396484375 * 2 ^ 468 : Nat) : Int) ≤ (47634570951673268064580353630562816185573850659957222807606740775136226484555259540424613712996792749598180546678087425236963388664262668120499619742772260363 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 30167839863698062379782720022136415446690479745907012790961502706720548966251688683936245414746715828969529556803892108423259270505571833764554402581014642688 rfl
  have hInt13 : (47634570951673268064580353630562816185573850659957222807606740775136226484555259540424613712996792749598180546678087425236963388664262668120499619742772260363 : Int) * 1099511627776 < ((1583698955483 : Int)+1) * ((43392181396484375 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2903322091752051140211513236767790866400202165365958951846301355998538642907916827405447392729526404045165176281218987552565103596395014235445597418985357311 rfl
  have hBridge14 : (rdn q11EdgeS002G033082P05AtanPositive.lo) = N3.frac (1583698955483) 1099511627776 := root129_rdn_cert (1583698955483 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((43392181396484375 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 43392181396484375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt16 : ((1583698955486 : Int)-1) * ((43392181396484375 * 2 ^ 468 : Nat) : Int) < (47634570951706494949175855881164016919537117810189004145771195458145678323539363728866095303241103670487295264563826761127073329064526915415134078410802434549 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 558861920323814226591947124405794963003750736660149804454376456171424170405345471912201950038316025088418472401668345564498045760576058751004033314690433023 rfl
  have hInt17 : (47634570951706494949175855881164016919537117810189004145771195458145678323539363728866095303241103670487295264563826761127073329064526915415134078410802434549 : Int) * 1099511627776 ≤ (1583698955486 : Int) * ((43392181396484375 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 32512300035126299293402286134498411350086931174612821938353427606547663438754260039429490857437926207926276260683442750411326328341390789248995966685309566976 rfl
  have hBridge18 : (rup q11EdgeS002G033082P05AtanPositive.hi) = N3.frac (1583698955486) 1099511627776 := root129_rup_cert (1583698955486 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G033082P05AtanValue.lo = N3.frac (1583698955483) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G033082P05AtanValue.hi = N3.frac (791849477743) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1583698955483 : Int) * 1099511627776 = (1583698955483 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G033082P05AtanPositive.lo) = q11EdgeS002G033082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1583698955486 : Int) * 549755813888 = (791849477743 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G033082P05AtanPositive.hi) = q11EdgeS002G033082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G033082P05 : EV := ⟨⟨((-80850939885 : Rat) / 137438953472), ((-646807519077 : Rat) / 1099511627776)⟩, ⟨((232003909023 : Rat) / 549755813888), ((464007818047 : Rat) / 1099511627776)⟩, ⟨((1583698955483 : Rat) / 1099511627776), ((791849477743 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G033082P05AtU_exact : edge q11EdgeS002G033082P05U q11EdgeS002G033082Y = q11EdgeS002G033082P05 := by
  refine q11Edge082_exact q11EdgeS002G033082P05U q11EdgeS002G033082Y q11EdgeS002G033082P05LogArgument q11EdgeS002G033082P05AtanArgument q11EdgeS002G033082P05LogValue q11EdgeS002G033082P05AtanValue q11EdgeS002G033082P05
    q11EdgeS002G033082P05LogArgument_exact q11EdgeS002G033082P05AtanArgument_exact q11EdgeS002G033082P05LogValue_exact q11EdgeS002G033082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082P05U = N3.frac (29060198014450651) (19218764272370000) := rfl
  have hBridge5 : q11EdgeS002G033082Y = N3.frac (3049582265625) (15375011417896) := rfl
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
  have hInt17 : 0 < (19218764272370000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19218764272369999 rfl
  have hInt18 : (0 : Int) * 19218764272370000 ≤ (29060198014450651 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29060198014450651 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G033082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15375011417896 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15375011417895 rfl
  have hInt22 : (0 : Int) * 15375011417896 ≤ (3049582265625 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3049582265625 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G033082P05LogValue.lo = N3.frac (232003909023) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G033082P05LogValue.hi = N3.frac (464007818047) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (232003909023 : Int) * (549755813888 : Int) = (232003909023 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P05LogValue.lo) = N3.frac (232003909023) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (464007818047 : Int) * (1099511627776 : Int) = (464007818047 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P05LogValue.hi) = N3.frac (464007818047) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G033082P05AtanValue.lo = N3.frac (1583698955483) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G033082P05AtanValue.hi = N3.frac (791849477743) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((232003909023 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-317751904865 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P05LogValue.lo) - (1 : Rat)) = N3.frac (-317751904865) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2113125478895677092134912000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (29060198014450651 : Int) * (-317751904865 : Int) * (2113125478895677092134912000 : Int) = (-1846786654969157030357863423 : Int) * 19218764272370000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G033082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P05LogValue.lo) - (1 : Rat))) = N3.frac (-1846786654969157030357863423) (2113125478895677092134912000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15375011417896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (16905003831165416737079296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (3049582265625 : Int) * (1583698955483 : Int) * (16905003831165416737079296 : Int) = (4829620248729793156171875 : Int) * 15375011417896 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G033082Y * q11EdgeS002G033082P05AtanValue.lo) = N3.frac (4829620248729793156171875) (16905003831165416737079296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2113125478895677092134912000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (16905003831165416737079296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (264140684861959636516864000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1846786654969157030357863423 : Int) * 16905003831165416737079296 + (4829620248729793156171875 : Int) * 2113125478895677092134912000) * (264140684861959636516864000 : Int) = (-155385515484741610729547381 : Int) * 2113125478895677092134912000 * 16905003831165416737079296 := rfl
  have hBridge57 : ((q11EdgeS002G033082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082P05AtanValue.lo)) = N3.frac (-155385515484741610729547381) (264140684861959636516864000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((464007818047 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-635503809729 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P05LogValue.hi) - (1 : Rat)) = N3.frac (-635503809729) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (21131254788956770921349120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (29060198014450651 : Int) * (-635503809729 : Int) * (21131254788956770921349120000 : Int) = (-18467866549662510105564183579 : Int) * 19218764272370000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G033082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P05LogValue.hi) - (1 : Rat))) = N3.frac (-18467866549662510105564183579) (21131254788956770921349120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15375011417896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8452501915582708368539648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (3049582265625 : Int) * (791849477743 : Int) * (8452501915582708368539648 : Int) = (2414810124369470951484375 : Int) * 15375011417896 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G033082Y * q11EdgeS002G033082P05AtanValue.hi) = N3.frac (2414810124369470951484375) (8452501915582708368539648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (21131254788956770921349120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8452501915582708368539648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (21131254788956770921349120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-18467866549662510105564183579 : Int) * 8452501915582708368539648 + (2414810124369470951484375 : Int) * 21131254788956770921349120000) * (21131254788956770921349120000 : Int) = (-12430841238738832726853246079 : Int) * 21131254788956770921349120000 * 8452501915582708368539648 := rfl
  have hBridge77 : ((q11EdgeS002G033082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082P05AtanValue.hi)) = N3.frac (-12430841238738832726853246079) (21131254788956770921349120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (264140684861959636516864000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-646807519080 : Int) * 264140684861959636516864000 ≤ (-155385515484741610729547381 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 215122658566588638737465344 rfl
  have hInt80 : (-155385515484741610729547381 : Int) * 1099511627776 < ((-646807519080 : Int)+1) * 264140684861959636516864000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49018026295370997779398655 rfl
  have hBridge81 : (rdn ((q11EdgeS002G033082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082P05AtanValue.lo))) = N3.frac (-646807519080) 1099511627776 := root129_rdn_cert (-646807519080 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (21131254788956770921349120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-646807519077 : Int)-1) * 21131254788956770921349120000 < (-12430841238738832726853246079 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19473270583203189307731869695 rfl
  have hInt84 : (-12430841238738832726853246079 : Int) * 1099511627776 ≤ (-646807519077 : Int) * 21131254788956770921349120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1657984205753581613617250304 rfl
  have hBridge85 : (rup ((q11EdgeS002G033082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082P05AtanValue.hi))) = N3.frac (-646807519077) 1099511627776 := root129_rup_cert (-646807519077 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G033082P05.g.lo = N3.frac (-80850939885) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-646807519080 : Int) * 137438953472 = (-80850939885 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G033082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082P05AtanValue.lo))) = q11EdgeS002G033082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G033082P05.g.hi = N3.frac (-646807519077) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-646807519077 : Int) * 1099511627776 = (-646807519077 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G033082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082P05AtanValue.hi))) = q11EdgeS002G033082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G033082P05.l.lo = N3.frac (232003909023) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (232003909023 : Int) * 549755813888 = (232003909023 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P05LogValue.lo) = q11EdgeS002G033082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G033082P05.l.hi = N3.frac (464007818047) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (464007818047 : Int) * 1099511627776 = (464007818047 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P05LogValue.hi) = q11EdgeS002G033082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G033082P05.a.lo = N3.frac (1583698955483) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1583698955483 : Int) * 1099511627776 = (1583698955483 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G033082P05AtanValue.lo = q11EdgeS002G033082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G033082P05.a.hi = N3.frac (791849477743) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (791849477743 : Int) * 549755813888 = (791849477743 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G033082P05AtanValue.hi = q11EdgeS002G033082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G033082P05_exact : edge (q11EdgeS002G033082X - pinnedEdge 5) q11EdgeS002G033082Y = q11EdgeS002G033082P05 := by
  rw [q11EdgeS002G033082P05U_exact]
  exact q11EdgeS002G033082P05AtU_exact

end Li2Lean.P0.Q11Data
end
