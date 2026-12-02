/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G022.Coordinates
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
def q11EdgeS004G022082P06U : Rat := ((6095800449688021775769 : Rat) / 5813945009834792405000)
def q11EdgeS004G022082P06LogArgument : Rat := ((58500828252789862756084769004494328115541361 : Rat) / 33801956577382884354898591649445684025000000)
def q11EdgeS004G022082P06AtanArgument : Rat := ((2031933483229340591923 : Rat) / 1539915045650000000000)
theorem q11EdgeS004G022082P06U_exact : q11EdgeS004G022082X - pinnedEdge 6 = q11EdgeS004G022082P06U := by
  have hBridge1 : q11EdgeS004G022082X = N3.frac (11909745459522814180769) (5813945009834792405000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11909745459522814180769 : Int) * 32 - (32 : Int) * 5813945009834792405000) * (5813945009834792405000 : Int) = (6095800449688021775769 : Int) * 5813945009834792405000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G022082X - pinnedEdge 6) = N3.frac (6095800449688021775769) (5813945009834792405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G022082P06U = N3.frac (6095800449688021775769) (5813945009834792405000) := rfl
  have hInt9 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6095800449688021775769 : Int) * 5813945009834792405000 = (6095800449688021775769 : Int) * 5813945009834792405000 := rfl
  have hBridge12 : (q11EdgeS004G022082X - pinnedEdge 6) = q11EdgeS004G022082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G022082P06LogArgument_exact : q11EdgeS004G022082P06U ^ 2 + q11EdgeS004G022082Y ^ 2 = q11EdgeS004G022082P06LogArgument := by
  have hBridge1 : q11EdgeS004G022082P06U = N3.frac (6095800449688021775769) (5813945009834792405000) := rfl
  have hInt2 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6095800449688021775769 : Int) * (6095800449688021775769 : Int) * (33801956577382884354898591649445684025000000 : Int) = (37158783122416688500782269004494328115541361 : Int) * 5813945009834792405000 * 5813945009834792405000 := rfl
  have hBridge6 : (q11EdgeS004G022082P06U * q11EdgeS004G022082P06U) = N3.frac (37158783122416688500782269004494328115541361) (33801956577382884354898591649445684025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P06U ^ 2) = (q11EdgeS004G022082P06U * q11EdgeS004G022082P06U) := pow_two q11EdgeS004G022082P06U
  have hBridge8 : (q11EdgeS004G022082P06U ^ 2) = N3.frac (37158783122416688500782269004494328115541361) (33801956577382884354898591649445684025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082Y = N3.frac (923949027390000000) (1162789001966958481) := rfl
  have hInt10 : (1162789001966958481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1162789001966958481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1352078263095315374195943665977827361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (923949027390000000 : Int) * (923949027390000000 : Int) * (1352078263095315374195943665977827361 : Int) = (853681805214926970212100000000000000 : Int) * 1162789001966958481 * 1162789001966958481 := rfl
  have hBridge14 : (q11EdgeS004G022082Y * q11EdgeS004G022082Y) = N3.frac (853681805214926970212100000000000000) (1352078263095315374195943665977827361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G022082Y ^ 2) = (q11EdgeS004G022082Y * q11EdgeS004G022082Y) := pow_two q11EdgeS004G022082Y
  have hBridge16 : (q11EdgeS004G022082Y ^ 2) = N3.frac (853681805214926970212100000000000000) (1352078263095315374195943665977827361) := hBridge15.trans hBridge14
  have hInt17 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1352078263095315374195943665977827361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((37158783122416688500782269004494328115541361 : Int) * 1352078263095315374195943665977827361 + (853681805214926970212100000000000000 : Int) * 33801956577382884354898591649445684025000000) * (33801956577382884354898591649445684025000000 : Int) = (58500828252789862756084769004494328115541361 : Int) * 33801956577382884354898591649445684025000000 * 1352078263095315374195943665977827361 := rfl
  have hBridge21 : ((q11EdgeS004G022082P06U ^ 2) + (q11EdgeS004G022082Y ^ 2)) = N3.frac (58500828252789862756084769004494328115541361) (33801956577382884354898591649445684025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G022082P06LogArgument = N3.frac (58500828252789862756084769004494328115541361) (33801956577382884354898591649445684025000000) := rfl
  have hInt23 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58500828252789862756084769004494328115541361 : Int) * 33801956577382884354898591649445684025000000 = (58500828252789862756084769004494328115541361 : Int) * 33801956577382884354898591649445684025000000 := rfl
  have hBridge26 : ((q11EdgeS004G022082P06U ^ 2) + (q11EdgeS004G022082Y ^ 2)) = q11EdgeS004G022082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G022082P06AtanArgument_exact : q11EdgeS004G022082P06U / q11EdgeS004G022082Y = q11EdgeS004G022082P06AtanArgument := by
  have hBridge1 : q11EdgeS004G022082P06U = N3.frac (6095800449688021775769) (5813945009834792405000) := rfl
  have hBridge2 : q11EdgeS004G022082Y = N3.frac (923949027390000000) (1162789001966958481) := rfl
  have hInt3 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1162789001966958481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1539915045650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (923949027390000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6095800449688021775769 : Int) * 1162789001966958481 * (1539915045650000000000 : Int) = (2031933483229340591923 : Int) * 5813945009834792405000 * (923949027390000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G022082P06U / q11EdgeS004G022082Y) = N3.frac (2031933483229340591923) (1539915045650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G022082P06AtanArgument = N3.frac (2031933483229340591923) (1539915045650000000000) := rfl
  have hInt10 : (1539915045650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1539915045650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2031933483229340591923 : Int) * 1539915045650000000000 = (2031933483229340591923 : Int) * 1539915045650000000000 := rfl
  have hBridge13 : (q11EdgeS004G022082P06U / q11EdgeS004G022082Y) = q11EdgeS004G022082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G022082P06LogK : Int := 1
def q11EdgeS004G022082P06LogDown : Rat := ((951458841609 : Rat) / 1099511627776)
def q11EdgeS004G022082P06LogUp : Rat := ((475729420805 : Rat) / 549755813888)
def q11EdgeS004G022082P06LogY : Rat := ((-148052786167 : Rat) / 2050970469385)
theorem q11EdgeS004G022082P06LogK_exact : logRed q11EdgeS004G022082P06LogArgument = q11EdgeS004G022082P06LogK := by
  have hBridge1 : q11EdgeS004G022082P06LogArgument = N3.frac (58500828252789862756084769004494328115541361) (33801956577382884354898591649445684025000000) := rfl
  have hInt2 : (33801956577382884354898591649445684025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (8918716810472644750618260858741461551212241 : Int) * 58500828252789862756084769004494328115541361 + (-15435565665267967400434743081310311122719901 : Int) * 33801956577382884354898591649445684025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G022082P06LogArgument.num = (58500828252789862756084769004494328115541361 : Int) ∧ q11EdgeS004G022082P06LogArgument.den = (33801956577382884354898591649445684025000000 : Nat) := N3.canonical hInt2 (8918716810472644750618260858741461551212241) (-15435565665267967400434743081310311122719901) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 58500828252789862756084769004494328115541361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (58500828252789862756084769004494328115541361 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 58500828252789862756084769004494328115541361 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 33801956577382884354898591649445684025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (33801956577382884354898591649445684025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 33801956577382884354898591649445684025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (67603913154765768709797183298891368050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58500828252789862756084769004494328115541361 : Int) * 1 * (67603913154765768709797183298891368050000000 : Int) = (58500828252789862756084769004494328115541361 : Int) * 33801956577382884354898591649445684025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G022082P06LogArgument / pow2z (1 : Int)) = N3.frac (58500828252789862756084769004494328115541361) (67603913154765768709797183298891368050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (67603913154765768709797183298891368050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67603913154765768709797183298891368049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (58500828252789862756084769004494328115541361 : Int) * 3 ≤ (4 : Int) * 67603913154765768709797183298891368050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 94913167860693486570934426182082487853375917 rfl
  have hBridge42 : (q11EdgeS004G022082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (67603913154765768709797183298891368050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67603913154765768709797183298891368049999999 rfl
  have hInt45 : (2 : Int) * 67603913154765768709797183298891368050000000 ≤ (58500828252789862756084769004494328115541361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40294658448838050848659940415700248246624083 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G022082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G022082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G022082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 58500828252789862756084769004494328115541361 : Int) - (Nat.log2 33801956577382884354898591649445684025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G022082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G022082P06LogDown_exact : rdn (q11EdgeS004G022082P06LogArgument / pow2z q11EdgeS004G022082P06LogK) = q11EdgeS004G022082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G022082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G022082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G022082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P06LogArgument = N3.frac (58500828252789862756084769004494328115541361) (33801956577382884354898591649445684025000000) := rfl
  have hInt10 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (67603913154765768709797183298891368050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (58500828252789862756084769004494328115541361 : Int) * 1 * (67603913154765768709797183298891368050000000 : Int) = (58500828252789862756084769004494328115541361 : Int) * 33801956577382884354898591649445684025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082P06LogArgument / pow2z q11EdgeS004G022082P06LogK) = N3.frac (58500828252789862756084769004494328115541361) (67603913154765768709797183298891368050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (67603913154765768709797183298891368050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (951458841609 : Int) * 67603913154765768709797183298891368050000000 ≤ (58500828252789862756084769004494328115541361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 316977864355505878287507296051244114443136 rfl
  have hInt18 : (58500828252789862756084769004494328115541361 : Int) * 1099511627776 < ((951458841609 : Int)+1) * 67603913154765768709797183298891368050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67286935290410262831509676002840123935556863 rfl
  have hBridge19 : (rdn (q11EdgeS004G022082P06LogArgument / pow2z q11EdgeS004G022082P06LogK)) = N3.frac (951458841609) 1099511627776 := root129_rdn_cert (951458841609 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G022082P06LogDown = N3.frac (951458841609) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (951458841609 : Int) * 1099511627776 = (951458841609 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G022082P06LogArgument / pow2z q11EdgeS004G022082P06LogK)) = q11EdgeS004G022082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G022082P06LogUp_exact : rup (q11EdgeS004G022082P06LogArgument / pow2z q11EdgeS004G022082P06LogK) = q11EdgeS004G022082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G022082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G022082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G022082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P06LogArgument = N3.frac (58500828252789862756084769004494328115541361) (33801956577382884354898591649445684025000000) := rfl
  have hInt10 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (67603913154765768709797183298891368050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (58500828252789862756084769004494328115541361 : Int) * 1 * (67603913154765768709797183298891368050000000 : Int) = (58500828252789862756084769004494328115541361 : Int) * 33801956577382884354898591649445684025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082P06LogArgument / pow2z q11EdgeS004G022082P06LogK) = N3.frac (58500828252789862756084769004494328115541361) (67603913154765768709797183298891368050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (67603913154765768709797183298891368050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((951458841610 : Int)-1) * 67603913154765768709797183298891368050000000 < (58500828252789862756084769004494328115541361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 316977864355505878287507296051244114443135 rfl
  have hInt18 : (58500828252789862756084769004494328115541361 : Int) * 1099511627776 ≤ (951458841610 : Int) * 67603913154765768709797183298891368050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67286935290410262831509676002840123935556864 rfl
  have hBridge19 : (rup (q11EdgeS004G022082P06LogArgument / pow2z q11EdgeS004G022082P06LogK)) = N3.frac (951458841610) 1099511627776 := root129_rup_cert (951458841610 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G022082P06LogUp = N3.frac (475729420805) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (951458841610 : Int) * 549755813888 = (475729420805 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G022082P06LogArgument / pow2z q11EdgeS004G022082P06LogK)) = q11EdgeS004G022082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G022082P06LogY_exact : logCoordinate q11EdgeS004G022082P06LogDown = q11EdgeS004G022082P06LogY := by
  have hBridge1 : q11EdgeS004G022082P06LogDown = N3.frac (951458841609) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((951458841609 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-148052786167 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G022082P06LogDown - (1 : Rat)) = N3.frac (-148052786167) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((951458841609 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2050970469385 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G022082P06LogDown + (1 : Rat)) = N3.frac (2050970469385) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2050970469385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2050970469385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-148052786167 : Int) * 1099511627776 * (2050970469385 : Int) = (-148052786167 : Int) * 1099511627776 * (2050970469385 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G022082P06LogDown - (1 : Rat)) / (q11EdgeS004G022082P06LogDown + (1 : Rat))) = N3.frac (-148052786167) (2050970469385) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G022082P06LogDown = ((q11EdgeS004G022082P06LogDown - (1 : Rat)) / (q11EdgeS004G022082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G022082P06LogDown = N3.frac (-148052786167) (2050970469385) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G022082P06LogY = N3.frac (-148052786167) (2050970469385) := rfl
  have hInt23 : (2050970469385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2050970469385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-148052786167 : Int) * 2050970469385 = (-148052786167 : Int) * 2050970469385 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G022082P06LogDown = q11EdgeS004G022082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G022082P06LogH0 : Rat := ((83117158744332132156725068024077382688802123725455610114162600561874219529279195573220365185399134572545656043602147987216692 : Rat) / 82972585306947005751407911331826469636661015760511624498844481787580401281740448538403683943914782070714819559942567255859375)
def q11EdgeS004G022082P06LogH1 : Rat := ((6595615616147449961249933393708686544344706060112710132858994376055910258477117683613008035955364853 : Rat) / 19724945309233067446589224698860071921494550080631495105203880252425168065463947787242040113087109375)
def q11EdgeS004G022082P06LogH2 : Rat := ((941341106768460664429241161394048563519354259263011178897014025063870171552 : Rat) / 4689180962759031007774760957005162693901754681900123159094994284937506359375)
def q11EdgeS004G022082P06LogH3 : Rat := ((159898438874647983194619169293151510502796774166093 : Rat) / 1114751790526341002268355319420176805255836476489375)
def q11EdgeS004G022082P06LogH4 : Rat := ((4224414106964445662184316 : Rat) / 37858318796603945000504025)
def q11EdgeS004G022082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G022082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G022082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G022082P06LogP1 : Rat := ((21919627491811426551889 : Rat) / 4206479866289327222278225)
def q11EdgeS004G022082P06LogP2 : Rat := ((480470069379775290589085337810108472009468321 : Rat) / 17694472865497476226481830466986933416759309150625)
def q11EdgeS004G022082P06LogP3 : Rat := ((10531724941769465950681728220083819907988368896976921961669208208369 : Rat) / 74431443853317952504361285031827979268281820347621002525317369602182640625)
def q11EdgeS004G022082P06LogP4 : Rat := ((230851487569806081291895037151046463237932980688923340843957342555733872115520673102559041 : Rat) / 313094369987826467406178169823175744785627779057642779447680638927383620086729329956222858937890625)
def q11EdgeS004G022082P06LogP5 : Rat := ((5060178613460685187582017344553609995526501823257680737862855597312830968574648012574296843209701961300672578449 : Rat) / 1317025163602333424625522402092483645026365329531930547600706060120323829868896008546090221331980667789124119999088369140625)
def q11EdgeS004G022082P06LogP6 : Rat := ((110917230249089060969682143946139142276508824196718035968124065724880825630103685588959693518358928190757226893170119809366446921640161 : Rat) / 5540039834089622813561676542741896726700318048254614712280773168723600153962905202610237852977262515633268402750355647892974723818963920097900390625)
theorem q11EdgeS004G022082P06LogH6_exact : hsum (q11EdgeS004G022082P06LogY ^ 2) 6 0 = q11EdgeS004G022082P06LogH6 := by
  have hBridge1 : q11EdgeS004G022082P06LogY = N3.frac (-148052786167) (2050970469385) := rfl
  have hInt2 : (2050970469385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2050970469385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4206479866289327222278225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-148052786167 : Int) * (-148052786167 : Int) * (4206479866289327222278225 : Int) = (21919627491811426551889 : Int) * 2050970469385 * 2050970469385 := rfl
  have hBridge6 : (q11EdgeS004G022082P06LogY * q11EdgeS004G022082P06LogY) = N3.frac (21919627491811426551889) (4206479866289327222278225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P06LogY ^ 2) = (q11EdgeS004G022082P06LogY * q11EdgeS004G022082P06LogY) := pow_two q11EdgeS004G022082P06LogY
  have hBridge8 : (q11EdgeS004G022082P06LogY ^ 2) = N3.frac (21919627491811426551889) (4206479866289327222278225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G022082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G022082P06LogH5_exact : hsum (q11EdgeS004G022082P06LogY ^ 2) 5 1 = q11EdgeS004G022082P06LogH5 := by
  have hBridge1 : q11EdgeS004G022082P06LogY = N3.frac (-148052786167) (2050970469385) := rfl
  have hInt2 : (2050970469385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2050970469385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4206479866289327222278225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-148052786167 : Int) * (-148052786167 : Int) * (4206479866289327222278225 : Int) = (21919627491811426551889 : Int) * 2050970469385 * 2050970469385 := rfl
  have hBridge6 : (q11EdgeS004G022082P06LogY * q11EdgeS004G022082P06LogY) = N3.frac (21919627491811426551889) (4206479866289327222278225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P06LogY ^ 2) = (q11EdgeS004G022082P06LogY * q11EdgeS004G022082P06LogY) := pow_two q11EdgeS004G022082P06LogY
  have hBridge8 : (q11EdgeS004G022082P06LogY ^ 2) = N3.frac (21919627491811426551889) (4206479866289327222278225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4206479866289327222278225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21919627491811426551889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4206479866289327222278225 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G022082P06LogY ^ 2) * q11EdgeS004G022082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G022082P06LogY ^ 2) * q11EdgeS004G022082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G022082P06LogY ^ 2) * q11EdgeS004G022082P06LogH6)) = q11EdgeS004G022082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082P06LogY ^ 2) 5 0 q11EdgeS004G022082P06LogH6 q11EdgeS004G022082P06LogH5 q11EdgeS004G022082P06LogH6_exact hBridge32
theorem q11EdgeS004G022082P06LogH4_exact : hsum (q11EdgeS004G022082P06LogY ^ 2) 4 2 = q11EdgeS004G022082P06LogH4 := by
  have hBridge1 : q11EdgeS004G022082P06LogY = N3.frac (-148052786167) (2050970469385) := rfl
  have hInt2 : (2050970469385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2050970469385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4206479866289327222278225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-148052786167 : Int) * (-148052786167 : Int) * (4206479866289327222278225 : Int) = (21919627491811426551889 : Int) * 2050970469385 * 2050970469385 := rfl
  have hBridge6 : (q11EdgeS004G022082P06LogY * q11EdgeS004G022082P06LogY) = N3.frac (21919627491811426551889) (4206479866289327222278225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P06LogY ^ 2) = (q11EdgeS004G022082P06LogY * q11EdgeS004G022082P06LogY) := pow_two q11EdgeS004G022082P06LogY
  have hBridge8 : (q11EdgeS004G022082P06LogY ^ 2) = N3.frac (21919627491811426551889) (4206479866289327222278225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P06LogH4 = N3.frac (4224414106964445662184316) (37858318796603945000504025) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4206479866289327222278225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4206479866289327222278225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21919627491811426551889 : Int) * (1 : Int) * (4206479866289327222278225 : Int) = (1992693408346493322899 : Int) * 4206479866289327222278225 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G022082P06LogY ^ 2) * q11EdgeS004G022082P06LogH5) = N3.frac (1992693408346493322899) (4206479866289327222278225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4206479866289327222278225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37858318796603945000504025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4206479866289327222278225 + (1992693408346493322899 : Int) * 9) * (37858318796603945000504025 : Int) = (4224414106964445662184316 : Int) * 9 * 4206479866289327222278225 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G022082P06LogY ^ 2) * q11EdgeS004G022082P06LogH5)) = N3.frac (4224414106964445662184316) (37858318796603945000504025) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37858318796603945000504025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37858318796603945000504025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4224414106964445662184316 : Int) * 37858318796603945000504025 = (4224414106964445662184316 : Int) * 37858318796603945000504025 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G022082P06LogY ^ 2) * q11EdgeS004G022082P06LogH5)) = q11EdgeS004G022082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082P06LogY ^ 2) 4 1 q11EdgeS004G022082P06LogH5 q11EdgeS004G022082P06LogH4 q11EdgeS004G022082P06LogH5_exact hBridge32
theorem q11EdgeS004G022082P06LogH3_exact : hsum (q11EdgeS004G022082P06LogY ^ 2) 3 3 = q11EdgeS004G022082P06LogH3 := by
  have hBridge1 : q11EdgeS004G022082P06LogY = N3.frac (-148052786167) (2050970469385) := rfl
  have hInt2 : (2050970469385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2050970469385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4206479866289327222278225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-148052786167 : Int) * (-148052786167 : Int) * (4206479866289327222278225 : Int) = (21919627491811426551889 : Int) * 2050970469385 * 2050970469385 := rfl
  have hBridge6 : (q11EdgeS004G022082P06LogY * q11EdgeS004G022082P06LogY) = N3.frac (21919627491811426551889) (4206479866289327222278225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P06LogY ^ 2) = (q11EdgeS004G022082P06LogY * q11EdgeS004G022082P06LogY) := pow_two q11EdgeS004G022082P06LogY
  have hBridge8 : (q11EdgeS004G022082P06LogY ^ 2) = N3.frac (21919627491811426551889) (4206479866289327222278225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P06LogH3 = N3.frac (159898438874647983194619169293151510502796774166093) (1114751790526341002268355319420176805255836476489375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082P06LogH4 = N3.frac (4224414106964445662184316) (37858318796603945000504025) := rfl
  have hInt19 : (4206479866289327222278225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37858318796603945000504025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (159250255789477286038336474202882400750833782355625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21919627491811426551889 : Int) * (4224414106964445662184316 : Int) * (159250255789477286038336474202882400750833782355625 : Int) = (92597583595813879468956441467015678851855972924 : Int) * 4206479866289327222278225 * 37858318796603945000504025 := rfl
  have hBridge23 : ((q11EdgeS004G022082P06LogY ^ 2) * q11EdgeS004G022082P06LogH4) = N3.frac (92597583595813879468956441467015678851855972924) (159250255789477286038336474202882400750833782355625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (159250255789477286038336474202882400750833782355625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1114751790526341002268355319420176805255836476489375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 159250255789477286038336474202882400750833782355625 + (92597583595813879468956441467015678851855972924 : Int) * 7) * (1114751790526341002268355319420176805255836476489375 : Int) = (159898438874647983194619169293151510502796774166093 : Int) * 7 * 159250255789477286038336474202882400750833782355625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G022082P06LogY ^ 2) * q11EdgeS004G022082P06LogH4)) = N3.frac (159898438874647983194619169293151510502796774166093) (1114751790526341002268355319420176805255836476489375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1114751790526341002268355319420176805255836476489375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1114751790526341002268355319420176805255836476489375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (159898438874647983194619169293151510502796774166093 : Int) * 1114751790526341002268355319420176805255836476489375 = (159898438874647983194619169293151510502796774166093 : Int) * 1114751790526341002268355319420176805255836476489375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G022082P06LogY ^ 2) * q11EdgeS004G022082P06LogH4)) = q11EdgeS004G022082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082P06LogY ^ 2) 3 2 q11EdgeS004G022082P06LogH4 q11EdgeS004G022082P06LogH3 q11EdgeS004G022082P06LogH4_exact hBridge32
theorem q11EdgeS004G022082P06LogH2_exact : hsum (q11EdgeS004G022082P06LogY ^ 2) 2 4 = q11EdgeS004G022082P06LogH2 := by
  have hBridge1 : q11EdgeS004G022082P06LogY = N3.frac (-148052786167) (2050970469385) := rfl
  have hInt2 : (2050970469385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2050970469385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4206479866289327222278225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-148052786167 : Int) * (-148052786167 : Int) * (4206479866289327222278225 : Int) = (21919627491811426551889 : Int) * 2050970469385 * 2050970469385 := rfl
  have hBridge6 : (q11EdgeS004G022082P06LogY * q11EdgeS004G022082P06LogY) = N3.frac (21919627491811426551889) (4206479866289327222278225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P06LogY ^ 2) = (q11EdgeS004G022082P06LogY * q11EdgeS004G022082P06LogY) := pow_two q11EdgeS004G022082P06LogY
  have hBridge8 : (q11EdgeS004G022082P06LogY ^ 2) = N3.frac (21919627491811426551889) (4206479866289327222278225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P06LogH2 = N3.frac (941341106768460664429241161394048563519354259263011178897014025063870171552) (4689180962759031007774760957005162693901754681900123159094994284937506359375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082P06LogH3 = N3.frac (159898438874647983194619169293151510502796774166093) (1114751790526341002268355319420176805255836476489375) := rfl
  have hInt19 : (4206479866289327222278225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1114751790526341002268355319420176805255836476489375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4689180962759031007774760957005162693901754681900123159094994284937506359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21919627491811426551889 : Int) * (159898438874647983194619169293151510502796774166093 : Int) * (4689180962759031007774760957005162693901754681900123159094994284937506359375 : Int) = (3504914216654462874288969993016024739003322882986547078015168076368899677 : Int) * 4206479866289327222278225 * 1114751790526341002268355319420176805255836476489375 := rfl
  have hBridge23 : ((q11EdgeS004G022082P06LogY ^ 2) * q11EdgeS004G022082P06LogH3) = N3.frac (3504914216654462874288969993016024739003322882986547078015168076368899677) (4689180962759031007774760957005162693901754681900123159094994284937506359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4689180962759031007774760957005162693901754681900123159094994284937506359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4689180962759031007774760957005162693901754681900123159094994284937506359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4689180962759031007774760957005162693901754681900123159094994284937506359375 + (3504914216654462874288969993016024739003322882986547078015168076368899677 : Int) * 5) * (4689180962759031007774760957005162693901754681900123159094994284937506359375 : Int) = (941341106768460664429241161394048563519354259263011178897014025063870171552 : Int) * 5 * 4689180962759031007774760957005162693901754681900123159094994284937506359375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G022082P06LogY ^ 2) * q11EdgeS004G022082P06LogH3)) = N3.frac (941341106768460664429241161394048563519354259263011178897014025063870171552) (4689180962759031007774760957005162693901754681900123159094994284937506359375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4689180962759031007774760957005162693901754681900123159094994284937506359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4689180962759031007774760957005162693901754681900123159094994284937506359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (941341106768460664429241161394048563519354259263011178897014025063870171552 : Int) * 4689180962759031007774760957005162693901754681900123159094994284937506359375 = (941341106768460664429241161394048563519354259263011178897014025063870171552 : Int) * 4689180962759031007774760957005162693901754681900123159094994284937506359375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G022082P06LogY ^ 2) * q11EdgeS004G022082P06LogH3)) = q11EdgeS004G022082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082P06LogY ^ 2) 2 3 q11EdgeS004G022082P06LogH3 q11EdgeS004G022082P06LogH2 q11EdgeS004G022082P06LogH3_exact hBridge32
theorem q11EdgeS004G022082P06LogH1_exact : hsum (q11EdgeS004G022082P06LogY ^ 2) 1 5 = q11EdgeS004G022082P06LogH1 := by
  have hBridge1 : q11EdgeS004G022082P06LogY = N3.frac (-148052786167) (2050970469385) := rfl
  have hInt2 : (2050970469385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2050970469385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4206479866289327222278225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-148052786167 : Int) * (-148052786167 : Int) * (4206479866289327222278225 : Int) = (21919627491811426551889 : Int) * 2050970469385 * 2050970469385 := rfl
  have hBridge6 : (q11EdgeS004G022082P06LogY * q11EdgeS004G022082P06LogY) = N3.frac (21919627491811426551889) (4206479866289327222278225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P06LogY ^ 2) = (q11EdgeS004G022082P06LogY * q11EdgeS004G022082P06LogY) := pow_two q11EdgeS004G022082P06LogY
  have hBridge8 : (q11EdgeS004G022082P06LogY ^ 2) = N3.frac (21919627491811426551889) (4206479866289327222278225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P06LogH1 = N3.frac (6595615616147449961249933393708686544344706060112710132858994376055910258477117683613008035955364853) (19724945309233067446589224698860071921494550080631495105203880252425168065463947787242040113087109375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082P06LogH2 = N3.frac (941341106768460664429241161394048563519354259263011178897014025063870171552) (4689180962759031007774760957005162693901754681900123159094994284937506359375) := rfl
  have hInt19 : (4206479866289327222278225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4689180962759031007774760957005162693901754681900123159094994284937506359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19724945309233067446589224698860071921494550080631495105203880252425168065463947787242040113087109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21919627491811426551889 : Int) * (941341106768460664429241161394048563519354259263011178897014025063870171552 : Int) * (19724945309233067446589224698860071921494550080631495105203880252425168065463947787242040113087109375 : Int) = (20633846403094145720191827421995903846522699902211764457700958580854236655801754532327998259661728 : Int) * 4206479866289327222278225 * 4689180962759031007774760957005162693901754681900123159094994284937506359375 := rfl
  have hBridge23 : ((q11EdgeS004G022082P06LogY ^ 2) * q11EdgeS004G022082P06LogH2) = N3.frac (20633846403094145720191827421995903846522699902211764457700958580854236655801754532327998259661728) (19724945309233067446589224698860071921494550080631495105203880252425168065463947787242040113087109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19724945309233067446589224698860071921494550080631495105203880252425168065463947787242040113087109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19724945309233067446589224698860071921494550080631495105203880252425168065463947787242040113087109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19724945309233067446589224698860071921494550080631495105203880252425168065463947787242040113087109375 + (20633846403094145720191827421995903846522699902211764457700958580854236655801754532327998259661728 : Int) * 3) * (19724945309233067446589224698860071921494550080631495105203880252425168065463947787242040113087109375 : Int) = (6595615616147449961249933393708686544344706060112710132858994376055910258477117683613008035955364853 : Int) * 3 * 19724945309233067446589224698860071921494550080631495105203880252425168065463947787242040113087109375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G022082P06LogY ^ 2) * q11EdgeS004G022082P06LogH2)) = N3.frac (6595615616147449961249933393708686544344706060112710132858994376055910258477117683613008035955364853) (19724945309233067446589224698860071921494550080631495105203880252425168065463947787242040113087109375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19724945309233067446589224698860071921494550080631495105203880252425168065463947787242040113087109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19724945309233067446589224698860071921494550080631495105203880252425168065463947787242040113087109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6595615616147449961249933393708686544344706060112710132858994376055910258477117683613008035955364853 : Int) * 19724945309233067446589224698860071921494550080631495105203880252425168065463947787242040113087109375 = (6595615616147449961249933393708686544344706060112710132858994376055910258477117683613008035955364853 : Int) * 19724945309233067446589224698860071921494550080631495105203880252425168065463947787242040113087109375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G022082P06LogY ^ 2) * q11EdgeS004G022082P06LogH2)) = q11EdgeS004G022082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082P06LogY ^ 2) 1 4 q11EdgeS004G022082P06LogH2 q11EdgeS004G022082P06LogH1 q11EdgeS004G022082P06LogH2_exact hBridge32
theorem q11EdgeS004G022082P06LogH0_exact : hsum (q11EdgeS004G022082P06LogY ^ 2) 0 6 = q11EdgeS004G022082P06LogH0 := by
  have hBridge1 : q11EdgeS004G022082P06LogY = N3.frac (-148052786167) (2050970469385) := rfl
  have hInt2 : (2050970469385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2050970469385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4206479866289327222278225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-148052786167 : Int) * (-148052786167 : Int) * (4206479866289327222278225 : Int) = (21919627491811426551889 : Int) * 2050970469385 * 2050970469385 := rfl
  have hBridge6 : (q11EdgeS004G022082P06LogY * q11EdgeS004G022082P06LogY) = N3.frac (21919627491811426551889) (4206479866289327222278225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P06LogY ^ 2) = (q11EdgeS004G022082P06LogY * q11EdgeS004G022082P06LogY) := pow_two q11EdgeS004G022082P06LogY
  have hBridge8 : (q11EdgeS004G022082P06LogY ^ 2) = N3.frac (21919627491811426551889) (4206479866289327222278225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P06LogH0 = N3.frac (83117158744332132156725068024077382688802123725455610114162600561874219529279195573220365185399134572545656043602147987216692) (82972585306947005751407911331826469636661015760511624498844481787580401281740448538403683943914782070714819559942567255859375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082P06LogH1 = N3.frac (6595615616147449961249933393708686544344706060112710132858994376055910258477117683613008035955364853) (19724945309233067446589224698860071921494550080631495105203880252425168065463947787242040113087109375) := rfl
  have hInt19 : (4206479866289327222278225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19724945309233067446589224698860071921494550080631495105203880252425168065463947787242040113087109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (82972585306947005751407911331826469636661015760511624498844481787580401281740448538403683943914782070714819559942567255859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21919627491811426551889 : Int) * (6595615616147449961249933393708686544344706060112710132858994376055910258477117683613008035955364853 : Int) * (82972585306947005751407911331826469636661015760511624498844481787580401281740448538403683943914782070714819559942567255859375 : Int) = (144573437385126405317156692250913052141107964943985615318118774293818247538747034816681241484352501830836483659580731357317 : Int) * 4206479866289327222278225 * 19724945309233067446589224698860071921494550080631495105203880252425168065463947787242040113087109375 := rfl
  have hBridge23 : ((q11EdgeS004G022082P06LogY ^ 2) * q11EdgeS004G022082P06LogH1) = N3.frac (144573437385126405317156692250913052141107964943985615318118774293818247538747034816681241484352501830836483659580731357317) (82972585306947005751407911331826469636661015760511624498844481787580401281740448538403683943914782070714819559942567255859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (82972585306947005751407911331826469636661015760511624498844481787580401281740448538403683943914782070714819559942567255859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (82972585306947005751407911331826469636661015760511624498844481787580401281740448538403683943914782070714819559942567255859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 82972585306947005751407911331826469636661015760511624498844481787580401281740448538403683943914782070714819559942567255859375 + (144573437385126405317156692250913052141107964943985615318118774293818247538747034816681241484352501830836483659580731357317 : Int) * 1) * (82972585306947005751407911331826469636661015760511624498844481787580401281740448538403683943914782070714819559942567255859375 : Int) = (83117158744332132156725068024077382688802123725455610114162600561874219529279195573220365185399134572545656043602147987216692 : Int) * 1 * 82972585306947005751407911331826469636661015760511624498844481787580401281740448538403683943914782070714819559942567255859375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G022082P06LogY ^ 2) * q11EdgeS004G022082P06LogH1)) = N3.frac (83117158744332132156725068024077382688802123725455610114162600561874219529279195573220365185399134572545656043602147987216692) (82972585306947005751407911331826469636661015760511624498844481787580401281740448538403683943914782070714819559942567255859375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (82972585306947005751407911331826469636661015760511624498844481787580401281740448538403683943914782070714819559942567255859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (82972585306947005751407911331826469636661015760511624498844481787580401281740448538403683943914782070714819559942567255859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (83117158744332132156725068024077382688802123725455610114162600561874219529279195573220365185399134572545656043602147987216692 : Int) * 82972585306947005751407911331826469636661015760511624498844481787580401281740448538403683943914782070714819559942567255859375 = (83117158744332132156725068024077382688802123725455610114162600561874219529279195573220365185399134572545656043602147987216692 : Int) * 82972585306947005751407911331826469636661015760511624498844481787580401281740448538403683943914782070714819559942567255859375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G022082P06LogY ^ 2) * q11EdgeS004G022082P06LogH1)) = q11EdgeS004G022082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082P06LogY ^ 2) 0 5 q11EdgeS004G022082P06LogH1 q11EdgeS004G022082P06LogH0 q11EdgeS004G022082P06LogH1_exact hBridge32
theorem q11EdgeS004G022082P06LogP0_exact : (q11EdgeS004G022082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G022082P06LogP0 := by
  have hBridge1 : q11EdgeS004G022082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G022082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G022082P06LogP1_exact : (q11EdgeS004G022082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G022082P06LogP1 := by
  have hBridge1 : q11EdgeS004G022082P06LogP1 = N3.frac (21919627491811426551889) (4206479866289327222278225) := rfl
  have hBridge2 : q11EdgeS004G022082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G022082P06LogY = N3.frac (-148052786167) (2050970469385) := rfl
  have hInt4 : (2050970469385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2050970469385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4206479866289327222278225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-148052786167 : Int) * (-148052786167 : Int) * (4206479866289327222278225 : Int) = (21919627491811426551889 : Int) * 2050970469385 * 2050970469385 := rfl
  have hBridge8 : (q11EdgeS004G022082P06LogY * q11EdgeS004G022082P06LogY) = N3.frac (21919627491811426551889) (4206479866289327222278225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P06LogY ^ 2) = (q11EdgeS004G022082P06LogY * q11EdgeS004G022082P06LogY) := pow_two q11EdgeS004G022082P06LogY
  have hBridge10 : (q11EdgeS004G022082P06LogY ^ 2) = N3.frac (21919627491811426551889) (4206479866289327222278225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4206479866289327222278225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4206479866289327222278225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (21919627491811426551889 : Int) * (4206479866289327222278225 : Int) = (21919627491811426551889 : Int) * 1 * 4206479866289327222278225 := rfl
  have hBridge15 : (q11EdgeS004G022082P06LogP0 * (q11EdgeS004G022082P06LogY ^ 2)) = N3.frac (21919627491811426551889) (4206479866289327222278225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4206479866289327222278225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4206479866289327222278225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21919627491811426551889 : Int) * 4206479866289327222278225 = (21919627491811426551889 : Int) * 4206479866289327222278225 := rfl
  have hBridge19 : (q11EdgeS004G022082P06LogP0 * (q11EdgeS004G022082P06LogY ^ 2)) = q11EdgeS004G022082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P06LogY ^ 2) 0 q11EdgeS004G022082P06LogP0 q11EdgeS004G022082P06LogP1 q11EdgeS004G022082P06LogP0_exact hBridge19
theorem q11EdgeS004G022082P06LogP2_exact : (q11EdgeS004G022082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G022082P06LogP2 := by
  have hBridge1 : q11EdgeS004G022082P06LogP2 = N3.frac (480470069379775290589085337810108472009468321) (17694472865497476226481830466986933416759309150625) := rfl
  have hBridge2 : q11EdgeS004G022082P06LogP1 = N3.frac (21919627491811426551889) (4206479866289327222278225) := rfl
  have hBridge3 : q11EdgeS004G022082P06LogY = N3.frac (-148052786167) (2050970469385) := rfl
  have hInt4 : (2050970469385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2050970469385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4206479866289327222278225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-148052786167 : Int) * (-148052786167 : Int) * (4206479866289327222278225 : Int) = (21919627491811426551889 : Int) * 2050970469385 * 2050970469385 := rfl
  have hBridge8 : (q11EdgeS004G022082P06LogY * q11EdgeS004G022082P06LogY) = N3.frac (21919627491811426551889) (4206479866289327222278225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P06LogY ^ 2) = (q11EdgeS004G022082P06LogY * q11EdgeS004G022082P06LogY) := pow_two q11EdgeS004G022082P06LogY
  have hBridge10 : (q11EdgeS004G022082P06LogY ^ 2) = N3.frac (21919627491811426551889) (4206479866289327222278225) := hBridge9.trans hBridge8
  have hInt11 : (4206479866289327222278225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4206479866289327222278225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17694472865497476226481830466986933416759309150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21919627491811426551889 : Int) * (21919627491811426551889 : Int) * (17694472865497476226481830466986933416759309150625 : Int) = (480470069379775290589085337810108472009468321 : Int) * 4206479866289327222278225 * 4206479866289327222278225 := rfl
  have hBridge15 : (q11EdgeS004G022082P06LogP1 * (q11EdgeS004G022082P06LogY ^ 2)) = N3.frac (480470069379775290589085337810108472009468321) (17694472865497476226481830466986933416759309150625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17694472865497476226481830466986933416759309150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17694472865497476226481830466986933416759309150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (480470069379775290589085337810108472009468321 : Int) * 17694472865497476226481830466986933416759309150625 = (480470069379775290589085337810108472009468321 : Int) * 17694472865497476226481830466986933416759309150625 := rfl
  have hBridge19 : (q11EdgeS004G022082P06LogP1 * (q11EdgeS004G022082P06LogY ^ 2)) = q11EdgeS004G022082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P06LogY ^ 2) 1 q11EdgeS004G022082P06LogP1 q11EdgeS004G022082P06LogP2 q11EdgeS004G022082P06LogP1_exact hBridge19
theorem q11EdgeS004G022082P06LogP3_exact : (q11EdgeS004G022082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G022082P06LogP3 := by
  have hBridge1 : q11EdgeS004G022082P06LogP3 = N3.frac (10531724941769465950681728220083819907988368896976921961669208208369) (74431443853317952504361285031827979268281820347621002525317369602182640625) := rfl
  have hBridge2 : q11EdgeS004G022082P06LogP2 = N3.frac (480470069379775290589085337810108472009468321) (17694472865497476226481830466986933416759309150625) := rfl
  have hBridge3 : q11EdgeS004G022082P06LogY = N3.frac (-148052786167) (2050970469385) := rfl
  have hInt4 : (2050970469385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2050970469385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4206479866289327222278225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-148052786167 : Int) * (-148052786167 : Int) * (4206479866289327222278225 : Int) = (21919627491811426551889 : Int) * 2050970469385 * 2050970469385 := rfl
  have hBridge8 : (q11EdgeS004G022082P06LogY * q11EdgeS004G022082P06LogY) = N3.frac (21919627491811426551889) (4206479866289327222278225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P06LogY ^ 2) = (q11EdgeS004G022082P06LogY * q11EdgeS004G022082P06LogY) := pow_two q11EdgeS004G022082P06LogY
  have hBridge10 : (q11EdgeS004G022082P06LogY ^ 2) = N3.frac (21919627491811426551889) (4206479866289327222278225) := hBridge9.trans hBridge8
  have hInt11 : (17694472865497476226481830466986933416759309150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4206479866289327222278225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (74431443853317952504361285031827979268281820347621002525317369602182640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (480470069379775290589085337810108472009468321 : Int) * (21919627491811426551889 : Int) * (74431443853317952504361285031827979268281820347621002525317369602182640625 : Int) = (10531724941769465950681728220083819907988368896976921961669208208369 : Int) * 17694472865497476226481830466986933416759309150625 * 4206479866289327222278225 := rfl
  have hBridge15 : (q11EdgeS004G022082P06LogP2 * (q11EdgeS004G022082P06LogY ^ 2)) = N3.frac (10531724941769465950681728220083819907988368896976921961669208208369) (74431443853317952504361285031827979268281820347621002525317369602182640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (74431443853317952504361285031827979268281820347621002525317369602182640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (74431443853317952504361285031827979268281820347621002525317369602182640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10531724941769465950681728220083819907988368896976921961669208208369 : Int) * 74431443853317952504361285031827979268281820347621002525317369602182640625 = (10531724941769465950681728220083819907988368896976921961669208208369 : Int) * 74431443853317952504361285031827979268281820347621002525317369602182640625 := rfl
  have hBridge19 : (q11EdgeS004G022082P06LogP2 * (q11EdgeS004G022082P06LogY ^ 2)) = q11EdgeS004G022082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P06LogY ^ 2) 2 q11EdgeS004G022082P06LogP2 q11EdgeS004G022082P06LogP3 q11EdgeS004G022082P06LogP2_exact hBridge19
theorem q11EdgeS004G022082P06LogP4_exact : (q11EdgeS004G022082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G022082P06LogP4 := by
  have hBridge1 : q11EdgeS004G022082P06LogP4 = N3.frac (230851487569806081291895037151046463237932980688923340843957342555733872115520673102559041) (313094369987826467406178169823175744785627779057642779447680638927383620086729329956222858937890625) := rfl
  have hBridge2 : q11EdgeS004G022082P06LogP3 = N3.frac (10531724941769465950681728220083819907988368896976921961669208208369) (74431443853317952504361285031827979268281820347621002525317369602182640625) := rfl
  have hBridge3 : q11EdgeS004G022082P06LogY = N3.frac (-148052786167) (2050970469385) := rfl
  have hInt4 : (2050970469385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2050970469385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4206479866289327222278225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-148052786167 : Int) * (-148052786167 : Int) * (4206479866289327222278225 : Int) = (21919627491811426551889 : Int) * 2050970469385 * 2050970469385 := rfl
  have hBridge8 : (q11EdgeS004G022082P06LogY * q11EdgeS004G022082P06LogY) = N3.frac (21919627491811426551889) (4206479866289327222278225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P06LogY ^ 2) = (q11EdgeS004G022082P06LogY * q11EdgeS004G022082P06LogY) := pow_two q11EdgeS004G022082P06LogY
  have hBridge10 : (q11EdgeS004G022082P06LogY ^ 2) = N3.frac (21919627491811426551889) (4206479866289327222278225) := hBridge9.trans hBridge8
  have hInt11 : (74431443853317952504361285031827979268281820347621002525317369602182640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4206479866289327222278225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (313094369987826467406178169823175744785627779057642779447680638927383620086729329956222858937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10531724941769465950681728220083819907988368896976921961669208208369 : Int) * (21919627491811426551889 : Int) * (313094369987826467406178169823175744785627779057642779447680638927383620086729329956222858937890625 : Int) = (230851487569806081291895037151046463237932980688923340843957342555733872115520673102559041 : Int) * 74431443853317952504361285031827979268281820347621002525317369602182640625 * 4206479866289327222278225 := rfl
  have hBridge15 : (q11EdgeS004G022082P06LogP3 * (q11EdgeS004G022082P06LogY ^ 2)) = N3.frac (230851487569806081291895037151046463237932980688923340843957342555733872115520673102559041) (313094369987826467406178169823175744785627779057642779447680638927383620086729329956222858937890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (313094369987826467406178169823175744785627779057642779447680638927383620086729329956222858937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (313094369987826467406178169823175744785627779057642779447680638927383620086729329956222858937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (230851487569806081291895037151046463237932980688923340843957342555733872115520673102559041 : Int) * 313094369987826467406178169823175744785627779057642779447680638927383620086729329956222858937890625 = (230851487569806081291895037151046463237932980688923340843957342555733872115520673102559041 : Int) * 313094369987826467406178169823175744785627779057642779447680638927383620086729329956222858937890625 := rfl
  have hBridge19 : (q11EdgeS004G022082P06LogP3 * (q11EdgeS004G022082P06LogY ^ 2)) = q11EdgeS004G022082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P06LogY ^ 2) 3 q11EdgeS004G022082P06LogP3 q11EdgeS004G022082P06LogP4 q11EdgeS004G022082P06LogP3_exact hBridge19
theorem q11EdgeS004G022082P06LogP5_exact : (q11EdgeS004G022082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G022082P06LogP5 := by
  have hBridge1 : q11EdgeS004G022082P06LogP5 = N3.frac (5060178613460685187582017344553609995526501823257680737862855597312830968574648012574296843209701961300672578449) (1317025163602333424625522402092483645026365329531930547600706060120323829868896008546090221331980667789124119999088369140625) := rfl
  have hBridge2 : q11EdgeS004G022082P06LogP4 = N3.frac (230851487569806081291895037151046463237932980688923340843957342555733872115520673102559041) (313094369987826467406178169823175744785627779057642779447680638927383620086729329956222858937890625) := rfl
  have hBridge3 : q11EdgeS004G022082P06LogY = N3.frac (-148052786167) (2050970469385) := rfl
  have hInt4 : (2050970469385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2050970469385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4206479866289327222278225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-148052786167 : Int) * (-148052786167 : Int) * (4206479866289327222278225 : Int) = (21919627491811426551889 : Int) * 2050970469385 * 2050970469385 := rfl
  have hBridge8 : (q11EdgeS004G022082P06LogY * q11EdgeS004G022082P06LogY) = N3.frac (21919627491811426551889) (4206479866289327222278225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P06LogY ^ 2) = (q11EdgeS004G022082P06LogY * q11EdgeS004G022082P06LogY) := pow_two q11EdgeS004G022082P06LogY
  have hBridge10 : (q11EdgeS004G022082P06LogY ^ 2) = N3.frac (21919627491811426551889) (4206479866289327222278225) := hBridge9.trans hBridge8
  have hInt11 : (313094369987826467406178169823175744785627779057642779447680638927383620086729329956222858937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4206479866289327222278225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1317025163602333424625522402092483645026365329531930547600706060120323829868896008546090221331980667789124119999088369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (230851487569806081291895037151046463237932980688923340843957342555733872115520673102559041 : Int) * (21919627491811426551889 : Int) * (1317025163602333424625522402092483645026365329531930547600706060120323829868896008546090221331980667789124119999088369140625 : Int) = (5060178613460685187582017344553609995526501823257680737862855597312830968574648012574296843209701961300672578449 : Int) * 313094369987826467406178169823175744785627779057642779447680638927383620086729329956222858937890625 * 4206479866289327222278225 := rfl
  have hBridge15 : (q11EdgeS004G022082P06LogP4 * (q11EdgeS004G022082P06LogY ^ 2)) = N3.frac (5060178613460685187582017344553609995526501823257680737862855597312830968574648012574296843209701961300672578449) (1317025163602333424625522402092483645026365329531930547600706060120323829868896008546090221331980667789124119999088369140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1317025163602333424625522402092483645026365329531930547600706060120323829868896008546090221331980667789124119999088369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1317025163602333424625522402092483645026365329531930547600706060120323829868896008546090221331980667789124119999088369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5060178613460685187582017344553609995526501823257680737862855597312830968574648012574296843209701961300672578449 : Int) * 1317025163602333424625522402092483645026365329531930547600706060120323829868896008546090221331980667789124119999088369140625 = (5060178613460685187582017344553609995526501823257680737862855597312830968574648012574296843209701961300672578449 : Int) * 1317025163602333424625522402092483645026365329531930547600706060120323829868896008546090221331980667789124119999088369140625 := rfl
  have hBridge19 : (q11EdgeS004G022082P06LogP4 * (q11EdgeS004G022082P06LogY ^ 2)) = q11EdgeS004G022082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P06LogY ^ 2) 4 q11EdgeS004G022082P06LogP4 q11EdgeS004G022082P06LogP5 q11EdgeS004G022082P06LogP4_exact hBridge19
theorem q11EdgeS004G022082P06LogP6_exact : (q11EdgeS004G022082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G022082P06LogP6 := by
  have hBridge1 : q11EdgeS004G022082P06LogP6 = N3.frac (110917230249089060969682143946139142276508824196718035968124065724880825630103685588959693518358928190757226893170119809366446921640161) (5540039834089622813561676542741896726700318048254614712280773168723600153962905202610237852977262515633268402750355647892974723818963920097900390625) := rfl
  have hBridge2 : q11EdgeS004G022082P06LogP5 = N3.frac (5060178613460685187582017344553609995526501823257680737862855597312830968574648012574296843209701961300672578449) (1317025163602333424625522402092483645026365329531930547600706060120323829868896008546090221331980667789124119999088369140625) := rfl
  have hBridge3 : q11EdgeS004G022082P06LogY = N3.frac (-148052786167) (2050970469385) := rfl
  have hInt4 : (2050970469385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2050970469385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4206479866289327222278225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-148052786167 : Int) * (-148052786167 : Int) * (4206479866289327222278225 : Int) = (21919627491811426551889 : Int) * 2050970469385 * 2050970469385 := rfl
  have hBridge8 : (q11EdgeS004G022082P06LogY * q11EdgeS004G022082P06LogY) = N3.frac (21919627491811426551889) (4206479866289327222278225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P06LogY ^ 2) = (q11EdgeS004G022082P06LogY * q11EdgeS004G022082P06LogY) := pow_two q11EdgeS004G022082P06LogY
  have hBridge10 : (q11EdgeS004G022082P06LogY ^ 2) = N3.frac (21919627491811426551889) (4206479866289327222278225) := hBridge9.trans hBridge8
  have hInt11 : (1317025163602333424625522402092483645026365329531930547600706060120323829868896008546090221331980667789124119999088369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4206479866289327222278225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5540039834089622813561676542741896726700318048254614712280773168723600153962905202610237852977262515633268402750355647892974723818963920097900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5060178613460685187582017344553609995526501823257680737862855597312830968574648012574296843209701961300672578449 : Int) * (21919627491811426551889 : Int) * (5540039834089622813561676542741896726700318048254614712280773168723600153962905202610237852977262515633268402750355647892974723818963920097900390625 : Int) = (110917230249089060969682143946139142276508824196718035968124065724880825630103685588959693518358928190757226893170119809366446921640161 : Int) * 1317025163602333424625522402092483645026365329531930547600706060120323829868896008546090221331980667789124119999088369140625 * 4206479866289327222278225 := rfl
  have hBridge15 : (q11EdgeS004G022082P06LogP5 * (q11EdgeS004G022082P06LogY ^ 2)) = N3.frac (110917230249089060969682143946139142276508824196718035968124065724880825630103685588959693518358928190757226893170119809366446921640161) (5540039834089622813561676542741896726700318048254614712280773168723600153962905202610237852977262515633268402750355647892974723818963920097900390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5540039834089622813561676542741896726700318048254614712280773168723600153962905202610237852977262515633268402750355647892974723818963920097900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5540039834089622813561676542741896726700318048254614712280773168723600153962905202610237852977262515633268402750355647892974723818963920097900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (110917230249089060969682143946139142276508824196718035968124065724880825630103685588959693518358928190757226893170119809366446921640161 : Int) * 5540039834089622813561676542741896726700318048254614712280773168723600153962905202610237852977262515633268402750355647892974723818963920097900390625 = (110917230249089060969682143946139142276508824196718035968124065724880825630103685588959693518358928190757226893170119809366446921640161 : Int) * 5540039834089622813561676542741896726700318048254614712280773168723600153962905202610237852977262515633268402750355647892974723818963920097900390625 := rfl
  have hBridge19 : (q11EdgeS004G022082P06LogP5 * (q11EdgeS004G022082P06LogY ^ 2)) = q11EdgeS004G022082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P06LogY ^ 2) 5 q11EdgeS004G022082P06LogP5 q11EdgeS004G022082P06LogP6 q11EdgeS004G022082P06LogP5_exact hBridge19
def q11EdgeS004G022082P06LogPositive : QI := ⟨((301553282013 : Rat) / 549755813888), ((150776641007 : Rat) / 274877906944)⟩
theorem q11EdgeS004G022082P06LogPositive_exact : logPos q11EdgeS004G022082P06LogArgument q11EdgeS004G022082P06LogK = q11EdgeS004G022082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G022082P06LogArgument q11EdgeS004G022082P06LogK q11EdgeS004G022082P06LogDown q11EdgeS004G022082P06LogUp q11EdgeS004G022082P06LogY q11EdgeS004G022082P06LogH0 q11EdgeS004G022082P06LogP6 q11EdgeS004G022082P06LogPositive
    q11EdgeS004G022082P06LogDown_exact q11EdgeS004G022082P06LogUp_exact q11EdgeS004G022082P06LogY_exact q11EdgeS004G022082P06LogH0_exact q11EdgeS004G022082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082P06LogDown = N3.frac (951458841609) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G022082P06LogUp = N3.frac (475729420805) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G022082P06LogY = N3.frac (-148052786167) (2050970469385) := rfl
  have hBridge7 : q11EdgeS004G022082P06LogH0 = N3.frac (83117158744332132156725068024077382688802123725455610114162600561874219529279195573220365185399134572545656043602147987216692) (82972585306947005751407911331826469636661015760511624498844481787580401281740448538403683943914782070714819559942567255859375) := rfl
  have hBridge8 : q11EdgeS004G022082P06LogP6 = N3.frac (110917230249089060969682143946139142276508824196718035968124065724880825630103685588959693518358928190757226893170119809366446921640161) (5540039834089622813561676542741896726700318048254614712280773168723600153962905202610237852977262515633268402750355647892974723818963920097900390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (951458841609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 951458841608 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G022082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2050970469385 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2050970469384 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-148052786167 : Int) * 1 < (0 : Int) * 2050970469385 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148052786166 rfl
  have hBridge16 : q11EdgeS004G022082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G022082P06LogY) = N3.frac (148052786167) (2050970469385) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-148052786167) (2050970469385))
  have hInt18 : (2050970469385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (82972585306947005751407911331826469636661015760511624498844481787580401281740448538403683943914782070714819559942567255859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (170174322233076054687285378528838594920070093898467409246143932201990859480237863368550240857064088598013955735330986308391833735302734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-148052786167 : Int) * (83117158744332132156725068024077382688802123725455610114162600561874219529279195573220365185399134572545656043602147987216692 : Int) * (170174322233076054687285378528838594920070093898467409246143932201990859480237863368550240857064088598013955735330986308391833735302734375 : Int) = (-12305726930383199385426801027177257946686248329300356858882637959255797876718388137843767718363549381415958963068160044373282350169099564 : Int) * 2050970469385 * 82972585306947005751407911331826469636661015760511624498844481787580401281740448538403683943914782070714819559942567255859375 := rfl
  have hBridge22 : (q11EdgeS004G022082P06LogY * q11EdgeS004G022082P06LogH0) = N3.frac (-12305726930383199385426801027177257946686248329300356858882637959255797876718388137843767718363549381415958963068160044373282350169099564) (170174322233076054687285378528838594920070093898467409246143932201990859480237863368550240857064088598013955735330986308391833735302734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (170174322233076054687285378528838594920070093898467409246143932201990859480237863368550240857064088598013955735330986308391833735302734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (170174322233076054687285378528838594920070093898467409246143932201990859480237863368550240857064088598013955735330986308391833735302734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-12305726930383199385426801027177257946686248329300356858882637959255797876718388137843767718363549381415958963068160044373282350169099564 : Int) * (170174322233076054687285378528838594920070093898467409246143932201990859480237863368550240857064088598013955735330986308391833735302734375 : Int) = (-24611453860766398770853602054354515893372496658600713717765275918511595753436776275687535436727098762831917926136320088746564700338199128 : Int) * 1 * 170174322233076054687285378528838594920070093898467409246143932201990859480237863368550240857064088598013955735330986308391833735302734375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G022082P06LogY * q11EdgeS004G022082P06LogH0)) = N3.frac (-24611453860766398770853602054354515893372496658600713717765275918511595753436776275687535436727098762831917926136320088746564700338199128) (170174322233076054687285378528838594920070093898467409246143932201990859480237863368550240857064088598013955735330986308391833735302734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2050970469385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5540039834089622813561676542741896726700318048254614712280773168723600153962905202610237852977262515633268402750355647892974723818963920097900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11362458098934391226088196082514891944465746369657554216438824069767756009100357951275778056527270721420730396510586148134740155554921170967570399313131103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (148052786167 : Int) * (110917230249089060969682143946139142276508824196718035968124065724880825630103685588959693518358928190757226893170119809366446921640161 : Int) * (11362458098934391226088196082514891944465746369657554216438824069767756009100357951275778056527270721420730396510586148134740155554921170967570399313131103515625 : Int) = (16421604972304286890283176127615851996692750536085290922380887130892434728572154000540848960455450284181487899024417500889901369834146161452452887 : Int) * 2050970469385 * 5540039834089622813561676542741896726700318048254614712280773168723600153962905202610237852977262515633268402750355647892974723818963920097900390625 := rfl
  have hBridge32 : ((-q11EdgeS004G022082P06LogY) * q11EdgeS004G022082P06LogP6) = N3.frac (16421604972304286890283176127615851996692750536085290922380887130892434728572154000540848960455450284181487899024417500889901369834146161452452887) (11362458098934391226088196082514891944465746369657554216438824069767756009100357951275778056527270721420730396510586148134740155554921170967570399313131103515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2050970469385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2050970469385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4206479866289327222278225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-148052786167 : Int) * (-148052786167 : Int) * (4206479866289327222278225 : Int) = (21919627491811426551889 : Int) * 2050970469385 * 2050970469385 := rfl
  have hBridge37 : (q11EdgeS004G022082P06LogY * q11EdgeS004G022082P06LogY) = N3.frac (21919627491811426551889) (4206479866289327222278225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G022082P06LogY ^ 2) = (q11EdgeS004G022082P06LogY * q11EdgeS004G022082P06LogY) := pow_two q11EdgeS004G022082P06LogY
  have hBridge39 : (q11EdgeS004G022082P06LogY ^ 2) = N3.frac (21919627491811426551889) (4206479866289327222278225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4206479866289327222278225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4206479866289327222278225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4206479866289327222278225 - (21919627491811426551889 : Int) * 1) * (4206479866289327222278225 : Int) = (4184560238797515795726336 : Int) * 1 * 4206479866289327222278225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G022082P06LogY ^ 2)) = N3.frac (4184560238797515795726336) (4206479866289327222278225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (11362458098934391226088196082514891944465746369657554216438824069767756009100357951275778056527270721420730396510586148134740155554921170967570399313131103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4206479866289327222278225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (11303249245727716458448086995451338490935886638951401618116069371520393459637345235795118998423844422653660645500160861281003791420689442579534158233600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4184560238797515795726336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (16421604972304286890283176127615851996692750536085290922380887130892434728572154000540848960455450284181487899024417500889901369834146161452452887 : Int) * 4206479866289327222278225 * (11303249245727716458448086995451338490935886638951401618116069371520393459637345235795118998423844422653660645500160861281003791420689442579534158233600000000000 : Int) = (16421604972304286890283176127615851996692750536085290922380887130892434728572154000540848960455450284181487899024417500889901369834146161452452887 : Int) * 11362458098934391226088196082514891944465746369657554216438824069767756009100357951275778056527270721420730396510586148134740155554921170967570399313131103515625 * (4184560238797515795726336 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G022082P06LogY) * q11EdgeS004G022082P06LogP6) / ((1 : Rat) - (q11EdgeS004G022082P06LogY ^ 2))) = N3.frac (16421604972304286890283176127615851996692750536085290922380887130892434728572154000540848960455450284181487899024417500889901369834146161452452887) (11303249245727716458448086995451338490935886638951401618116069371520393459637345235795118998423844422653660645500160861281003791420689442579534158233600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (11303249245727716458448086995451338490935886638951401618116069371520393459637345235795118998423844422653660645500160861281003791420689442579534158233600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (5651624622863858229224043497725669245467943319475700809058034685760196729818672617897559499211922211326830322750080430640501895710344721289767079116800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (16421604972304286890283176127615851996692750536085290922380887130892434728572154000540848960455450284181487899024417500889901369834146161452452887 : Int) * (5651624622863858229224043497725669245467943319475700809058034685760196729818672617897559499211922211326830322750080430640501895710344721289767079116800000000000 : Int) = (16421604972304286890283176127615851996692750536085290922380887130892434728572154000540848960455450284181487899024417500889901369834146161452452887 : Int) * 1 * 11303249245727716458448086995451338490935886638951401618116069371520393459637345235795118998423844422653660645500160861281003791420689442579534158233600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G022082P06LogY) * q11EdgeS004G022082P06LogP6) / ((1 : Rat) - (q11EdgeS004G022082P06LogY ^ 2)))) = N3.frac (16421604972304286890283176127615851996692750536085290922380887130892434728572154000540848960455450284181487899024417500889901369834146161452452887) (5651624622863858229224043497725669245467943319475700809058034685760196729818672617897559499211922211326830322750080430640501895710344721289767079116800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G022082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G022082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G022082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G022082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((475729420805 : Int) * 1099511627776 - (951458841609 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G022082P06LogUp - q11EdgeS004G022082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (951458841609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (951458841609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (951458841609 : Int) = (1 : Int) * 1099511627776 * (951458841609 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G022082P06LogUp - q11EdgeS004G022082P06LogDown) / q11EdgeS004G022082P06LogDown) = N3.frac (1) (951458841609) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (170174322233076054687285378528838594920070093898467409246143932201990859480237863368550240857064088598013955735330986308391833735302734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (5651624622863858229224043497725669245467943319475700809058034685760196729818672617897559499211922211326830322750080430640501895710344721289767079116800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (23736823416028204562740982690447810830965361941797943398043745680192826265238424995169749896690073287572687355550337808690107961983447829417021732290560000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-24611453860766398770853602054354515893372496658600713717765275918511595753436776275687535436727098762831917926136320088746564700338199128 : Int) * 5651624622863858229224043497725669245467943319475700809058034685760196729818672617897559499211922211326830322750080430640501895710344721289767079116800000000000 - (16421604972304286890283176127615851996692750536085290922380887130892434728572154000540848960455450284181487899024417500889901369834146161452452887 : Int) * 170174322233076054687285378528838594920070093898467409246143932201990859480237863368550240857064088598013955735330986308391833735302734375) * (23736823416028204562740982690447810830965361941797943398043745680192826265238424995169749896690073287572687355550337808690107961983447829417021732290560000000000 : Int) = (-3432937041492158427831456186410438464398552456467157806269889069785705312333085608349612667301952960513477317485976678724080850449468754653888401034547199029959 : Int) * 170174322233076054687285378528838594920070093898467409246143932201990859480237863368550240857064088598013955735330986308391833735302734375 * 5651624622863858229224043497725669245467943319475700809058034685760196729818672617897559499211922211326830322750080430640501895710344721289767079116800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G022082P06LogY * q11EdgeS004G022082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G022082P06LogY) * q11EdgeS004G022082P06LogP6) / ((1 : Rat) - (q11EdgeS004G022082P06LogY ^ 2))))) = N3.frac (-3432937041492158427831456186410438464398552456467157806269889069785705312333085608349612667301952960513477317485976678724080850449468754653888401034547199029959) (23736823416028204562740982690447810830965361941797943398043745680192826265238424995169749896690073287572687355550337808690107961983447829417021732290560000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G022082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (23736823416028204562740982690447810830965361941797943398043745680192826265238424995169749896690073287572687355550337808690107961983447829417021732290560000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1159024580860752175915087045432022013230730563564352704982604769540665344982344970467272944174319984744760124782731338314946677831223038545753014272000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-3432937041492158427831456186410438464398552456467157806269889069785705312333085608349612667301952960513477317485976678724080850449468754653888401034547199029959 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 23736823416028204562740982690447810830965361941797943398043745680192826265238424995169749896690073287572687355550337808690107961983447829417021732290560000000000) * (1159024580860752175915087045432022013230730563564352704982604769540665344982344970467272944174319984744760124782731338314946677831223038545753014272000000000000000000000 : Int) = (635750741444193422732431296727795180297264912949443079452792779608837482277543453906565795414655029741283537070199812675717010444373123497246007059412142295160740202549 : Int) * 23736823416028204562740982690447810830965361941797943398043745680192826265238424995169749896690073287572687355550337808690107961983447829417021732290560000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G022082P06LogY * q11EdgeS004G022082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G022082P06LogY) * q11EdgeS004G022082P06LogP6) / ((1 : Rat) - (q11EdgeS004G022082P06LogY ^ 2))))) + ((q11EdgeS004G022082P06LogK : Rat) * L2.lo)) = N3.frac (635750741444193422732431296727795180297264912949443079452792779608837482277543453906565795414655029741283537070199812675717010444373123497246007059412142295160740202549) (1159024580860752175915087045432022013230730563564352704982604769540665344982344970467272944174319984744760124782731338314946677831223038545753014272000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (170174322233076054687285378528838594920070093898467409246143932201990859480237863368550240857064088598013955735330986308391833735302734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5651624622863858229224043497725669245467943319475700809058034685760196729818672617897559499211922211326830322750080430640501895710344721289767079116800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (118684117080141022813704913452239054154826809708989716990218728400964131326192124975848749483450366437863436777751689043450539809917239147085108661452800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-24611453860766398770853602054354515893372496658600713717765275918511595753436776275687535436727098762831917926136320088746564700338199128 : Int) * 5651624622863858229224043497725669245467943319475700809058034685760196729818672617897559499211922211326830322750080430640501895710344721289767079116800000000000 + (16421604972304286890283176127615851996692750536085290922380887130892434728572154000540848960455450284181487899024417500889901369834146161452452887 : Int) * 170174322233076054687285378528838594920070093898467409246143932201990859480237863368550240857064088598013955735330986308391833735302734375) * (118684117080141022813704913452239054154826809708989716990218728400964131326192124975848749483450366437863436777751689043450539809917239147085108661452800000000000 : Int) = (-17164685207460102431748444152002800428595402416551927935826929766709786564405930559489463306041742086911047458517947771128645226712306397411908971033954992128541 : Int) * 170174322233076054687285378528838594920070093898467409246143932201990859480237863368550240857064088598013955735330986308391833735302734375 * 5651624622863858229224043497725669245467943319475700809058034685760196729818672617897559499211922211326830322750080430640501895710344721289767079116800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G022082P06LogY * q11EdgeS004G022082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G022082P06LogY) * q11EdgeS004G022082P06LogP6) / ((1 : Rat) - (q11EdgeS004G022082P06LogY ^ 2))))) = N3.frac (-17164685207460102431748444152002800428595402416551927935826929766709786564405930559489463306041742086911047458517947771128645226712306397411908971033954992128541) (118684117080141022813704913452239054154826809708989716990218728400964131326192124975848749483450366437863436777751689043450539809917239147085108661452800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (118684117080141022813704913452239054154826809708989716990218728400964131326192124975848749483450366437863436777751689043450539809917239147085108661452800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (951458841609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (118684117080141022813704913452239054154826809708989716990218728400964131326192124975848749483450366437863436777751689043450539809917239147085108661452800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-17164685207460102431748444152002800428595402416551927935826929766709786564405930559489463306041742086911047458517947771128645226712306397411908971033954992128541 : Int) * 951458841609 + (1 : Int) * 118684117080141022813704913452239054154826809708989716990218728400964131326192124975848749483450366437863436777751689043450539809917239147085108661452800000000000) * (118684117080141022813704913452239054154826809708989716990218728400964131326192124975848749483450366437863436777751689043450539809917239147085108661452800000000000 : Int) = (-17164685207335363334385666151898250334464143987445701966790715722168511052441532990199470229737726781624389193582776967001099504185592081252490131174754992128541 : Int) * 118684117080141022813704913452239054154826809708989716990218728400964131326192124975848749483450366437863436777751689043450539809917239147085108661452800000000000 * 951458841609 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G022082P06LogY * q11EdgeS004G022082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G022082P06LogY) * q11EdgeS004G022082P06LogP6) / ((1 : Rat) - (q11EdgeS004G022082P06LogY ^ 2))))) + ((q11EdgeS004G022082P06LogUp - q11EdgeS004G022082P06LogDown) / q11EdgeS004G022082P06LogDown)) = N3.frac (-17164685207335363334385666151898250334464143987445701966790715722168511052441532990199470229737726781624389193582776967001099504185592081252490131174754992128541) (118684117080141022813704913452239054154826809708989716990218728400964131326192124975848749483450366437863436777751689043450539809917239147085108661452800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G022082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (118684117080141022813704913452239054154826809708989716990218728400964131326192124975848749483450366437863436777751689043450539809917239147085108661452800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1159024580860752175915087045432022013230730563564352704982604769540665344982344970467272944174319984744760124782731338314946677831223038545753014272000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-17164685207335363334385666151898250334464143987445701966790715722168511052441532990199470229737726781624389193582776967001099504185592081252490131174754992128541 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 118684117080141022813704913452239054154826809708989716990218728400964131326192124975848749483450366437863436777751689043450539809917239147085108661452800000000000) * (1159024580860752175915087045432022013230730563564352704982604769540665344982344970467272944174319984744760124782731338314946677831223038545753014272000000000000000000000 : Int) = (635750741445418313405188121896096772195139163030911107955854854183730111439790658788885690317958058510022268938662281357915918499446398702913999381754898566335926810571 : Int) * 118684117080141022813704913452239054154826809708989716990218728400964131326192124975848749483450366437863436777751689043450539809917239147085108661452800000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G022082P06LogY * q11EdgeS004G022082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G022082P06LogY) * q11EdgeS004G022082P06LogP6) / ((1 : Rat) - (q11EdgeS004G022082P06LogY ^ 2))))) + ((q11EdgeS004G022082P06LogUp - q11EdgeS004G022082P06LogDown) / q11EdgeS004G022082P06LogDown)) + ((q11EdgeS004G022082P06LogK : Rat) * L2.hi)) = N3.frac (635750741445418313405188121896096772195139163030911107955854854183730111439790658788885690317958058510022268938662281357915918499446398702913999381754898566335926810571) (1159024580860752175915087045432022013230730563564352704982604769540665344982344970467272944174319984744760124782731338314946677831223038545753014272000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1159024580860752175915087045432022013230730563564352704982604769540665344982344970467272944174319984744760124782731338314946677831223038545753014272000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (603106564026 : Int) * 1159024580860752175915087045432022013230730563564352704982604769540665344982344970467272944174319984744760124782731338314946677831223038545753014272000000000000000000000 ≤ (635750741444193422732431296727795180297264912949443079452792779608837482277543453906565795414655029741283537070199812675717010444373123497246007059412142295160740202549 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 500968917877156466053585918992126252653754042960675799702262199789340044641954887124509051867338526318126786047832675432573797781974842592171937539522107673694934401024 rfl
  have hInt115 : (635750741444193422732431296727795180297264912949443079452792779608837482277543453906565795414655029741283537070199812675717010444373123497246007059412142295160740202549 : Int) * 1099511627776 < ((603106564026 : Int)+1) * 1159024580860752175915087045432022013230730563564352704982604769540665344982344970467272944174319984744760124782731338314946677831223038545753014272000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 658055662983595709861501126439895760576976520603676905280342569751325300340390083342763892306981458426633338734898662882372880049248195953581076732477892326305065598975 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G022082P06LogY * q11EdgeS004G022082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G022082P06LogY) * q11EdgeS004G022082P06LogP6) / ((1 : Rat) - (q11EdgeS004G022082P06LogY ^ 2))))) + ((q11EdgeS004G022082P06LogK : Rat) * L2.lo))) = N3.frac (603106564026) 1099511627776 := root129_rdn_cert (603106564026 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1159024580860752175915087045432022013230730563564352704982604769540665344982344970467272944174319984744760124782731338314946677831223038545753014272000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((603106564028 : Int)-1) * 1159024580860752175915087045432022013230730563564352704982604769540665344982344970467272944174319984744760124782731338314946677831223038545753014272000000000000000000000 < (635750741445418313405188121896096772195139163030911107955854854183730111439790658788885690317958058510022268938662281357915918499446398702913999381754898566335926810571 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 688725874466900868351627338483874100653236110499669310931355340855426145925332084937195388199898680724541520393044367761002196290387223807373364789783603520520214020095 rfl
  have hInt119 : (635750741445418313405188121896096772195139163030911107955854854183730111439790658788885690317958058510022268938662281357915918499446398702913999381754898566335926810571 : Int) * 1099511627776 ≤ (603106564028 : Int) * 1159024580860752175915087045432022013230730563564352704982604769540665344982344970467272944174319984744760124782731338314946677831223038545753014272000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 470298706393851307563459706948147912577494453064683394051249428685239199057012885530077555974421304020218604389686970553944481540835814738379649482216396479479785979904 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G022082P06LogY * q11EdgeS004G022082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G022082P06LogY) * q11EdgeS004G022082P06LogP6) / ((1 : Rat) - (q11EdgeS004G022082P06LogY ^ 2))))) + ((q11EdgeS004G022082P06LogUp - q11EdgeS004G022082P06LogDown) / q11EdgeS004G022082P06LogDown)) + ((q11EdgeS004G022082P06LogK : Rat) * L2.hi))) = N3.frac (603106564028) 1099511627776 := root129_rup_cert (603106564028 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G022082P06LogPositive.lo = N3.frac (301553282013) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G022082P06LogPositive.hi = N3.frac (150776641007) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (603106564026 : Int) * 549755813888 = (301553282013 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G022082P06LogY * q11EdgeS004G022082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G022082P06LogY) * q11EdgeS004G022082P06LogP6) / ((1 : Rat) - (q11EdgeS004G022082P06LogY ^ 2))))) + ((q11EdgeS004G022082P06LogK : Rat) * L2.lo))) = q11EdgeS004G022082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (603106564028 : Int) * 274877906944 = (150776641007 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G022082P06LogY * q11EdgeS004G022082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G022082P06LogY) * q11EdgeS004G022082P06LogP6) / ((1 : Rat) - (q11EdgeS004G022082P06LogY ^ 2))))) + ((q11EdgeS004G022082P06LogUp - q11EdgeS004G022082P06LogDown) / q11EdgeS004G022082P06LogDown)) + ((q11EdgeS004G022082P06LogK : Rat) * L2.hi))) = q11EdgeS004G022082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G022082P06LogValue : QI := ⟨((301553282013 : Rat) / 549755813888), ((150776641007 : Rat) / 274877906944)⟩
theorem q11EdgeS004G022082P06LogValue_exact : logI q11EdgeS004G022082P06LogArgument = q11EdgeS004G022082P06LogValue := by
  refine q11LogI082_exact q11EdgeS004G022082P06LogArgument q11EdgeS004G022082P06LogK q11EdgeS004G022082P06LogPositive q11EdgeS004G022082P06LogValue q11EdgeS004G022082P06LogK_exact q11EdgeS004G022082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082P06LogArgument = N3.frac (58500828252789862756084769004494328115541361) (33801956577382884354898591649445684025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (33801956577382884354898591649445684025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33801956577382884354898591649445684024999999 rfl
  have hInt7 : (0 : Int) * 33801956577382884354898591649445684025000000 < (58500828252789862756084769004494328115541361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58500828252789862756084769004494328115541360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G022082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G022082P06LogPositive.lo = N3.frac (301553282013) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G022082P06LogPositive.hi = N3.frac (150776641007) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G022082P06LogValue.lo = N3.frac (301553282013) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G022082P06LogValue.hi = N3.frac (150776641007) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (301553282013 : Int) * 549755813888 = (301553282013 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G022082P06LogPositive.lo = q11EdgeS004G022082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (150776641007 : Int) * 274877906944 = (150776641007 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G022082P06LogPositive.hi = q11EdgeS004G022082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G022082P06AtanMagnitude : Rat := ((2031933483229340591923 : Rat) / 1539915045650000000000)
def q11EdgeS004G022082P06AtanReduced : Rat := ((1539915045650000000000 : Rat) / 2031933483229340591923)
def q11EdgeS004G022082P06AtanRatio : Rat := ((63859732911978224231 : Rat) / 12747479069867362367692)
def q11EdgeS004G022082P06AtanDown : Rat := ((688513769 : Rat) / 137438953472)
def q11EdgeS004G022082P06AtanUp : Rat := ((5508110153 : Rat) / 1099511627776)
def q11EdgeS004G022082P06AtanIndex : Nat := 3
theorem q11EdgeS004G022082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G022082P06AtanArgument = q11EdgeS004G022082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS004G022082P06AtanArgument = N3.frac (2031933483229340591923) (1539915045650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1539915045650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1539915045649999999999 rfl
  have hInt5 : (0 : Int) * 1539915045650000000000 ≤ (2031933483229340591923 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2031933483229340591923 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G022082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G022082P06AtanMagnitude = N3.frac (2031933483229340591923) (1539915045650000000000) := rfl
  have hInt8 : (1539915045650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1539915045650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2031933483229340591923 : Int) * 1539915045650000000000 = (2031933483229340591923 : Int) * 1539915045650000000000 := rfl
  have hBridge11 : q11EdgeS004G022082P06AtanArgument = q11EdgeS004G022082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G022082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS004G022082P06AtanMagnitude = q11EdgeS004G022082P06AtanReduced := by
  have hBridge1 : q11EdgeS004G022082P06AtanMagnitude = N3.frac (2031933483229340591923) (1539915045650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1539915045650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1539915045649999999999 rfl
  have hInt5 : (1 : Int) * 1539915045650000000000 < (2031933483229340591923 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 492018437579340591922 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G022082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1539915045650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2031933483229340591923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2031933483229340591923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1539915045650000000000 * (2031933483229340591923 : Int) = (1539915045650000000000 : Int) * 1 * (2031933483229340591923 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G022082P06AtanMagnitude) = N3.frac (1539915045650000000000) (2031933483229340591923) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G022082P06AtanReduced = N3.frac (1539915045650000000000) (2031933483229340591923) := rfl
  have hInt14 : (2031933483229340591923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2031933483229340591923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1539915045650000000000 : Int) * 2031933483229340591923 = (1539915045650000000000 : Int) * 2031933483229340591923 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G022082P06AtanMagnitude) = q11EdgeS004G022082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G022082P06AtanIndex_exact : atIdx q11EdgeS004G022082P06AtanReduced = q11EdgeS004G022082P06AtanIndex := by
  have hBridge1 : q11EdgeS004G022082P06AtanReduced = N3.frac (1539915045650000000000) (2031933483229340591923) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2031933483229340591923 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2031933483229340591922 rfl
  have hInt12 : (1 : Int) * 2031933483229340591923 ≤ (1539915045650000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10287386881970659408077 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G022082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (2031933483229340591923 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2031933483229340591922 rfl
  have hInt24 : (3 : Int) * 2031933483229340591923 ≤ (1539915045650000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6223519915511978224231 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G022082P06AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (2031933483229340591923 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2031933483229340591922 rfl
  have hInt36 : (5 : Int) * 2031933483229340591923 ≤ (1539915045650000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2159652949053297040385 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G022082P06AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G022082P06AtanIndex]
theorem q11EdgeS004G022082P06AtanRatio_exact : (q11EdgeS004G022082P06AtanReduced - (q11EdgeS004G022082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS004G022082P06AtanReduced * ((q11EdgeS004G022082P06AtanIndex : Rat) / 4)) = q11EdgeS004G022082P06AtanRatio := by
  have hBridge1 : q11EdgeS004G022082P06AtanReduced = N3.frac (1539915045650000000000) (2031933483229340591923) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G022082P06AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G022082P06AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G022082P06AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G022082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2031933483229340591923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8127733932917362367692 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1539915045650000000000 : Int) * 4 - (3 : Int) * 2031933483229340591923) * (8127733932917362367692 : Int) = (63859732911978224231 : Int) * 2031933483229340591923 * 4 := rfl
  have hBridge16 : (q11EdgeS004G022082P06AtanReduced - ((q11EdgeS004G022082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (63859732911978224231) (8127733932917362367692) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2031933483229340591923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2031933483229340591923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1539915045650000000000 : Int) * (3 : Int) * (2031933483229340591923 : Int) = (1154936284237500000000 : Int) * 2031933483229340591923 * 4 := rfl
  have hBridge22 : (q11EdgeS004G022082P06AtanReduced * ((q11EdgeS004G022082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (1154936284237500000000) (2031933483229340591923) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2031933483229340591923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2031933483229340591923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2031933483229340591923 + (1154936284237500000000 : Int) * 1) * (2031933483229340591923 : Int) = (3186869767466840591923 : Int) * 1 * 2031933483229340591923 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G022082P06AtanReduced * ((q11EdgeS004G022082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3186869767466840591923) (2031933483229340591923) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8127733932917362367692 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2031933483229340591923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12747479069867362367692 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3186869767466840591923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (63859732911978224231 : Int) * 2031933483229340591923 * (12747479069867362367692 : Int) = (63859732911978224231 : Int) * 8127733932917362367692 * (3186869767466840591923 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G022082P06AtanReduced - ((q11EdgeS004G022082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G022082P06AtanReduced * ((q11EdgeS004G022082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (63859732911978224231) (12747479069867362367692) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G022082P06AtanRatio = N3.frac (63859732911978224231) (12747479069867362367692) := rfl
  have hInt35 : (12747479069867362367692 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12747479069867362367692 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (63859732911978224231 : Int) * 12747479069867362367692 = (63859732911978224231 : Int) * 12747479069867362367692 := rfl
  have hBridge38 : ((q11EdgeS004G022082P06AtanReduced - ((q11EdgeS004G022082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G022082P06AtanReduced * ((q11EdgeS004G022082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G022082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G022082P06AtanDown_exact : rdn q11EdgeS004G022082P06AtanRatio = q11EdgeS004G022082P06AtanDown := by
  have hBridge1 : q11EdgeS004G022082P06AtanRatio = N3.frac (63859732911978224231) (12747479069867362367692) := rfl
  have hInt2 : 0 < (12747479069867362367692 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (5508110152 : Int) * 12747479069867362367692 ≤ (63859732911978224231 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6245841901545673831072 rfl
  have hInt4 : (63859732911978224231 : Int) * 1099511627776 < ((5508110152 : Int)+1) * 12747479069867362367692 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6501637168321688536619 rfl
  have hBridge5 : (rdn q11EdgeS004G022082P06AtanRatio) = N3.frac (5508110152) 1099511627776 := root129_rdn_cert (5508110152 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G022082P06AtanDown = N3.frac (688513769) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5508110152 : Int) * 137438953472 = (688513769 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G022082P06AtanRatio) = q11EdgeS004G022082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G022082P06AtanUp_exact : rup q11EdgeS004G022082P06AtanRatio = q11EdgeS004G022082P06AtanUp := by
  have hBridge1 : q11EdgeS004G022082P06AtanRatio = N3.frac (63859732911978224231) (12747479069867362367692) := rfl
  have hInt2 : 0 < (12747479069867362367692 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((5508110153 : Int)-1) * 12747479069867362367692 < (63859732911978224231 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6245841901545673831071 rfl
  have hInt4 : (63859732911978224231 : Int) * 1099511627776 ≤ (5508110153 : Int) * 12747479069867362367692 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6501637168321688536620 rfl
  have hBridge5 : (rup q11EdgeS004G022082P06AtanRatio) = N3.frac (5508110153) 1099511627776 := root129_rup_cert (5508110153 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G022082P06AtanUp = N3.frac (5508110153) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5508110153 : Int) * 1099511627776 = (5508110153 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G022082P06AtanRatio) = q11EdgeS004G022082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G022082P06AtanH0 : Rat := ((8332935143008687856823789977117399015994396947343628914507413894520884521036176670564489225395858237438367214003797 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS004G022082P06AtanH1 : Rat := ((147046320377843239108733593507064996125831789855121107654329780765276879473775440259380351483 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS004G022082P06AtanH2 : Rat := ((4670727033891750958562853325453190429580691524540477700570149854685877 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS004G022082P06AtanH3 : Rat := ((35323690906418062002036363296525795862535788319 : Rat) / (693 * 2 ^ 148))
def q11EdgeS004G022082P06AtanH4 : Rat := ((207779858785373466134375 : Rat) / (99 * 2 ^ 74))
def q11EdgeS004G022082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G022082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G022082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G022082P06AtanP1 : Rat := ((474051210102585361 : Rat) / (1 * 2 ^ 74))
def q11EdgeS004G022082P06AtanP2 : Rat := ((224724549799725529031197376291500321 : Rat) / (1 * 2 ^ 148))
def q11EdgeS004G022082P06AtanP3 : Rat := ((106530944772318593771896565076392402994554811661400881 : Rat) / (1 * 2 ^ 222))
def q11EdgeS004G022082P06AtanP4 : Rat := ((50501123282689319310205396418409921857398039118263084321687829143103041 : Rat) / (1 * 2 ^ 296))
def q11EdgeS004G022082P06AtanP5 : Rat := ((23940118603698719835939422392958581308235676775362916584667284845675045822681156121182801 : Rat) / (1 * 2 ^ 370))
def q11EdgeS004G022082P06AtanP6 : Rat := ((11348842194082794323021333781690817369365645462082897971170514532357899219830851367856901833828107387576161 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS004G022082P06AtanH6_exact : hsum (-q11EdgeS004G022082P06AtanDown ^ 2) 6 0 = q11EdgeS004G022082P06AtanH6 := by
  have hBridge1 : q11EdgeS004G022082P06AtanDown = N3.frac (688513769) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (688513769 : Int) * (688513769 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (474051210102585361 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G022082P06AtanDown * q11EdgeS004G022082P06AtanDown) = N3.frac (474051210102585361) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P06AtanDown ^ 2) = (q11EdgeS004G022082P06AtanDown * q11EdgeS004G022082P06AtanDown) := pow_two q11EdgeS004G022082P06AtanDown
  have hBridge8 : (q11EdgeS004G022082P06AtanDown ^ 2) = N3.frac (474051210102585361) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082P06AtanDown ^ 2)) = N3.frac (-474051210102585361) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (474051210102585361) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G022082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G022082P06AtanH5_exact : hsum (-q11EdgeS004G022082P06AtanDown ^ 2) 5 1 = q11EdgeS004G022082P06AtanH5 := by
  have hBridge1 : q11EdgeS004G022082P06AtanDown = N3.frac (688513769) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (688513769 : Int) * (688513769 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (474051210102585361 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G022082P06AtanDown * q11EdgeS004G022082P06AtanDown) = N3.frac (474051210102585361) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P06AtanDown ^ 2) = (q11EdgeS004G022082P06AtanDown * q11EdgeS004G022082P06AtanDown) := pow_two q11EdgeS004G022082P06AtanDown
  have hBridge8 : (q11EdgeS004G022082P06AtanDown ^ 2) = N3.frac (474051210102585361) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082P06AtanDown ^ 2)) = N3.frac (-474051210102585361) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (474051210102585361) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-474051210102585361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G022082P06AtanDown ^ 2)) * q11EdgeS004G022082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G022082P06AtanDown ^ 2)) * q11EdgeS004G022082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G022082P06AtanDown ^ 2)) * q11EdgeS004G022082P06AtanH6)) = q11EdgeS004G022082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082P06AtanDown ^ 2) 5 0 q11EdgeS004G022082P06AtanH6 q11EdgeS004G022082P06AtanH5 q11EdgeS004G022082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3884e13e708cfc41 : q11EdgeS004G022082P06AtanH4 = N3.frac (207779858785373466134375) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G022082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P06AtanH4_exact : hsum (-q11EdgeS004G022082P06AtanDown ^ 2) 4 2 = q11EdgeS004G022082P06AtanH4 := by
  have hBridge1 : q11EdgeS004G022082P06AtanDown = N3.frac (688513769) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (688513769 : Int) * (688513769 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (474051210102585361 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G022082P06AtanDown * q11EdgeS004G022082P06AtanDown) = N3.frac (474051210102585361) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P06AtanDown ^ 2) = (q11EdgeS004G022082P06AtanDown * q11EdgeS004G022082P06AtanDown) := pow_two q11EdgeS004G022082P06AtanDown
  have hBridge8 : (q11EdgeS004G022082P06AtanDown ^ 2) = N3.frac (474051210102585361) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082P06AtanDown ^ 2)) = N3.frac (-474051210102585361) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (474051210102585361) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082P06AtanH4 = N3.frac (207779858785373466134375) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_3884e13e708cfc41
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-474051210102585361 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-474051210102585361 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G022082P06AtanDown ^ 2)) * q11EdgeS004G022082P06AtanH5) = N3.frac (-474051210102585361) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-474051210102585361 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207779858785373466134375 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G022082P06AtanDown ^ 2)) * q11EdgeS004G022082P06AtanH5)) = N3.frac (207779858785373466134375) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207779858785373466134375 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207779858785373466134375 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G022082P06AtanDown ^ 2)) * q11EdgeS004G022082P06AtanH5)) = q11EdgeS004G022082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082P06AtanDown ^ 2) 4 1 q11EdgeS004G022082P06AtanH5 q11EdgeS004G022082P06AtanH4 q11EdgeS004G022082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_322f8775e09b5373 : q11EdgeS004G022082P06AtanH3 = N3.frac (35323690906418062002036363296525795862535788319) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G022082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P06AtanH3_exact : hsum (-q11EdgeS004G022082P06AtanDown ^ 2) 3 3 = q11EdgeS004G022082P06AtanH3 := by
  have hBridge1 : q11EdgeS004G022082P06AtanDown = N3.frac (688513769) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (688513769 : Int) * (688513769 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (474051210102585361 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G022082P06AtanDown * q11EdgeS004G022082P06AtanDown) = N3.frac (474051210102585361) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P06AtanDown ^ 2) = (q11EdgeS004G022082P06AtanDown * q11EdgeS004G022082P06AtanDown) := pow_two q11EdgeS004G022082P06AtanDown
  have hBridge8 : (q11EdgeS004G022082P06AtanDown ^ 2) = N3.frac (474051210102585361) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082P06AtanDown ^ 2)) = N3.frac (-474051210102585361) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (474051210102585361) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082P06AtanH3 = N3.frac (35323690906418062002036363296525795862535788319) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_322f8775e09b5373
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082P06AtanH4 = N3.frac (207779858785373466134375) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_3884e13e708cfc41
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-474051210102585361 : Int) * (207779858785373466134375 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-98498293492150593744921049886966133884375 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G022082P06AtanDown ^ 2)) * q11EdgeS004G022082P06AtanH4) = N3.frac (-98498293492150593744921049886966133884375) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-98498293492150593744921049886966133884375 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35323690906418062002036363296525795862535788319 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G022082P06AtanDown ^ 2)) * q11EdgeS004G022082P06AtanH4)) = N3.frac (35323690906418062002036363296525795862535788319) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35323690906418062002036363296525795862535788319 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35323690906418062002036363296525795862535788319 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G022082P06AtanDown ^ 2)) * q11EdgeS004G022082P06AtanH4)) = q11EdgeS004G022082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082P06AtanDown ^ 2) 3 2 q11EdgeS004G022082P06AtanH4 q11EdgeS004G022082P06AtanH3 q11EdgeS004G022082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9b8a5bed8bbf77fe : q11EdgeS004G022082P06AtanH2 = N3.frac (4670727033891750958562853325453190429580691524540477700570149854685877) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G022082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P06AtanH2_exact : hsum (-q11EdgeS004G022082P06AtanDown ^ 2) 2 4 = q11EdgeS004G022082P06AtanH2 := by
  have hBridge1 : q11EdgeS004G022082P06AtanDown = N3.frac (688513769) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (688513769 : Int) * (688513769 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (474051210102585361 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G022082P06AtanDown * q11EdgeS004G022082P06AtanDown) = N3.frac (474051210102585361) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P06AtanDown ^ 2) = (q11EdgeS004G022082P06AtanDown * q11EdgeS004G022082P06AtanDown) := pow_two q11EdgeS004G022082P06AtanDown
  have hBridge8 : (q11EdgeS004G022082P06AtanDown ^ 2) = N3.frac (474051210102585361) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082P06AtanDown ^ 2)) = N3.frac (-474051210102585361) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (474051210102585361) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082P06AtanH2 = N3.frac (4670727033891750958562853325453190429580691524540477700570149854685877) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_9b8a5bed8bbf77fe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082P06AtanH3 = N3.frac (35323690906418062002036363296525795862535788319) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_322f8775e09b5373
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-474051210102585361 : Int) * (35323690906418062002036363296525795862535788319 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-16745238419477172641407674592116925388749332935296356210124198159 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G022082P06AtanDown ^ 2)) * q11EdgeS004G022082P06AtanH3) = N3.frac (-16745238419477172641407674592116925388749332935296356210124198159) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-16745238419477172641407674592116925388749332935296356210124198159 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4670727033891750958562853325453190429580691524540477700570149854685877 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G022082P06AtanDown ^ 2)) * q11EdgeS004G022082P06AtanH3)) = N3.frac (4670727033891750958562853325453190429580691524540477700570149854685877) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4670727033891750958562853325453190429580691524540477700570149854685877 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4670727033891750958562853325453190429580691524540477700570149854685877 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G022082P06AtanDown ^ 2)) * q11EdgeS004G022082P06AtanH3)) = q11EdgeS004G022082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082P06AtanDown ^ 2) 2 3 q11EdgeS004G022082P06AtanH3 q11EdgeS004G022082P06AtanH2 q11EdgeS004G022082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ea7c983ffb686b11 : q11EdgeS004G022082P06AtanH1 = N3.frac (147046320377843239108733593507064996125831789855121107654329780765276879473775440259380351483) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G022082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P06AtanH1_exact : hsum (-q11EdgeS004G022082P06AtanDown ^ 2) 1 5 = q11EdgeS004G022082P06AtanH1 := by
  have hBridge1 : q11EdgeS004G022082P06AtanDown = N3.frac (688513769) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (688513769 : Int) * (688513769 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (474051210102585361 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G022082P06AtanDown * q11EdgeS004G022082P06AtanDown) = N3.frac (474051210102585361) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P06AtanDown ^ 2) = (q11EdgeS004G022082P06AtanDown * q11EdgeS004G022082P06AtanDown) := pow_two q11EdgeS004G022082P06AtanDown
  have hBridge8 : (q11EdgeS004G022082P06AtanDown ^ 2) = N3.frac (474051210102585361) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082P06AtanDown ^ 2)) = N3.frac (-474051210102585361) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (474051210102585361) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082P06AtanH1 = N3.frac (147046320377843239108733593507064996125831789855121107654329780765276879473775440259380351483) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_ea7c983ffb686b11
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082P06AtanH2 = N3.frac (4670727033891750958562853325453190429580691524540477700570149854685877) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_9b8a5bed8bbf77fe
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-474051210102585361 : Int) * (4670727033891750958562853325453190429580691524540477700570149854685877 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-2214163802475243769829624986989875071084812638665438466607922492520602890428218233646597 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G022082P06AtanDown ^ 2)) * q11EdgeS004G022082P06AtanH2) = N3.frac (-2214163802475243769829624986989875071084812638665438466607922492520602890428218233646597) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-2214163802475243769829624986989875071084812638665438466607922492520602890428218233646597 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (147046320377843239108733593507064996125831789855121107654329780765276879473775440259380351483 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G022082P06AtanDown ^ 2)) * q11EdgeS004G022082P06AtanH2)) = N3.frac (147046320377843239108733593507064996125831789855121107654329780765276879473775440259380351483) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (147046320377843239108733593507064996125831789855121107654329780765276879473775440259380351483 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (147046320377843239108733593507064996125831789855121107654329780765276879473775440259380351483 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G022082P06AtanDown ^ 2)) * q11EdgeS004G022082P06AtanH2)) = q11EdgeS004G022082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082P06AtanDown ^ 2) 1 4 q11EdgeS004G022082P06AtanH2 q11EdgeS004G022082P06AtanH1 q11EdgeS004G022082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c27cc7c205b6f695 : q11EdgeS004G022082P06AtanH0 = N3.frac (8332935143008687856823789977117399015994396947343628914507413894520884521036176670564489225395858237438367214003797) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G022082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P06AtanH0_exact : hsum (-q11EdgeS004G022082P06AtanDown ^ 2) 0 6 = q11EdgeS004G022082P06AtanH0 := by
  have hBridge1 : q11EdgeS004G022082P06AtanDown = N3.frac (688513769) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (688513769 : Int) * (688513769 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (474051210102585361 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G022082P06AtanDown * q11EdgeS004G022082P06AtanDown) = N3.frac (474051210102585361) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P06AtanDown ^ 2) = (q11EdgeS004G022082P06AtanDown * q11EdgeS004G022082P06AtanDown) := pow_two q11EdgeS004G022082P06AtanDown
  have hBridge8 : (q11EdgeS004G022082P06AtanDown ^ 2) = N3.frac (474051210102585361) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082P06AtanDown ^ 2)) = N3.frac (-474051210102585361) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (474051210102585361) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082P06AtanH0 = N3.frac (8332935143008687856823789977117399015994396947343628914507413894520884521036176670564489225395858237438367214003797) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_c27cc7c205b6f695
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082P06AtanH1 = N3.frac (147046320377843239108733593507064996125831789855121107654329780765276879473775440259380351483) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_ea7c983ffb686b11
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-474051210102585361 : Int) * (147046320377843239108733593507064996125831789855121107654329780765276879473775440259380351483 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-69707486116249044549497186655051058904845390915317941367639030838253514472424195669012713042683911423190440363 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G022082P06AtanDown ^ 2)) * q11EdgeS004G022082P06AtanH1) = N3.frac (-69707486116249044549497186655051058904845390915317941367639030838253514472424195669012713042683911423190440363) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-69707486116249044549497186655051058904845390915317941367639030838253514472424195669012713042683911423190440363 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8332935143008687856823789977117399015994396947343628914507413894520884521036176670564489225395858237438367214003797 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G022082P06AtanDown ^ 2)) * q11EdgeS004G022082P06AtanH1)) = N3.frac (8332935143008687856823789977117399015994396947343628914507413894520884521036176670564489225395858237438367214003797) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8332935143008687856823789977117399015994396947343628914507413894520884521036176670564489225395858237438367214003797 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8332935143008687856823789977117399015994396947343628914507413894520884521036176670564489225395858237438367214003797 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G022082P06AtanDown ^ 2)) * q11EdgeS004G022082P06AtanH1)) = q11EdgeS004G022082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082P06AtanDown ^ 2) 0 5 q11EdgeS004G022082P06AtanH1 q11EdgeS004G022082P06AtanH0 q11EdgeS004G022082P06AtanH1_exact hBridge33
theorem q11EdgeS004G022082P06AtanP0_exact : (q11EdgeS004G022082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G022082P06AtanP0 := by
  have hBridge1 : q11EdgeS004G022082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G022082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a3223e24071c47fd : q11EdgeS004G022082P06AtanP1 = N3.frac (474051210102585361) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G022082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P06AtanP1_exact : (q11EdgeS004G022082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G022082P06AtanP1 := by
  have hBridge1 : q11EdgeS004G022082P06AtanP1 = N3.frac (474051210102585361) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_a3223e24071c47fd
  have hBridge2 : q11EdgeS004G022082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G022082P06AtanDown = N3.frac (688513769) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (688513769 : Int) * (688513769 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (474051210102585361 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G022082P06AtanDown * q11EdgeS004G022082P06AtanDown) = N3.frac (474051210102585361) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P06AtanDown ^ 2) = (q11EdgeS004G022082P06AtanDown * q11EdgeS004G022082P06AtanDown) := pow_two q11EdgeS004G022082P06AtanDown
  have hBridge10 : (q11EdgeS004G022082P06AtanDown ^ 2) = N3.frac (474051210102585361) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (474051210102585361 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (474051210102585361 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082P06AtanP0 * (q11EdgeS004G022082P06AtanDown ^ 2)) = N3.frac (474051210102585361) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (474051210102585361 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (474051210102585361 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082P06AtanP0 * (q11EdgeS004G022082P06AtanDown ^ 2)) = q11EdgeS004G022082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P06AtanDown ^ 2) 0 q11EdgeS004G022082P06AtanP0 q11EdgeS004G022082P06AtanP1 q11EdgeS004G022082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f342e2ac03fc756f : q11EdgeS004G022082P06AtanP2 = N3.frac (224724549799725529031197376291500321) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G022082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P06AtanP2_exact : (q11EdgeS004G022082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G022082P06AtanP2 := by
  have hBridge1 : q11EdgeS004G022082P06AtanP2 = N3.frac (224724549799725529031197376291500321) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_f342e2ac03fc756f
  have hBridge2 : q11EdgeS004G022082P06AtanP1 = N3.frac (474051210102585361) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_a3223e24071c47fd
  have hBridge3 : q11EdgeS004G022082P06AtanDown = N3.frac (688513769) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (688513769 : Int) * (688513769 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (474051210102585361 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G022082P06AtanDown * q11EdgeS004G022082P06AtanDown) = N3.frac (474051210102585361) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P06AtanDown ^ 2) = (q11EdgeS004G022082P06AtanDown * q11EdgeS004G022082P06AtanDown) := pow_two q11EdgeS004G022082P06AtanDown
  have hBridge10 : (q11EdgeS004G022082P06AtanDown ^ 2) = N3.frac (474051210102585361) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (474051210102585361 : Int) * (474051210102585361 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (224724549799725529031197376291500321 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082P06AtanP1 * (q11EdgeS004G022082P06AtanDown ^ 2)) = N3.frac (224724549799725529031197376291500321) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (224724549799725529031197376291500321 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (224724549799725529031197376291500321 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082P06AtanP1 * (q11EdgeS004G022082P06AtanDown ^ 2)) = q11EdgeS004G022082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P06AtanDown ^ 2) 1 q11EdgeS004G022082P06AtanP1 q11EdgeS004G022082P06AtanP2 q11EdgeS004G022082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8c025044144eda80 : q11EdgeS004G022082P06AtanP3 = N3.frac (106530944772318593771896565076392402994554811661400881) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G022082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P06AtanP3_exact : (q11EdgeS004G022082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G022082P06AtanP3 := by
  have hBridge1 : q11EdgeS004G022082P06AtanP3 = N3.frac (106530944772318593771896565076392402994554811661400881) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_8c025044144eda80
  have hBridge2 : q11EdgeS004G022082P06AtanP2 = N3.frac (224724549799725529031197376291500321) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_f342e2ac03fc756f
  have hBridge3 : q11EdgeS004G022082P06AtanDown = N3.frac (688513769) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (688513769 : Int) * (688513769 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (474051210102585361 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G022082P06AtanDown * q11EdgeS004G022082P06AtanDown) = N3.frac (474051210102585361) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P06AtanDown ^ 2) = (q11EdgeS004G022082P06AtanDown * q11EdgeS004G022082P06AtanDown) := pow_two q11EdgeS004G022082P06AtanDown
  have hBridge10 : (q11EdgeS004G022082P06AtanDown ^ 2) = N3.frac (474051210102585361) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (224724549799725529031197376291500321 : Int) * (474051210102585361 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (106530944772318593771896565076392402994554811661400881 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082P06AtanP2 * (q11EdgeS004G022082P06AtanDown ^ 2)) = N3.frac (106530944772318593771896565076392402994554811661400881) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (106530944772318593771896565076392402994554811661400881 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (106530944772318593771896565076392402994554811661400881 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082P06AtanP2 * (q11EdgeS004G022082P06AtanDown ^ 2)) = q11EdgeS004G022082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P06AtanDown ^ 2) 2 q11EdgeS004G022082P06AtanP2 q11EdgeS004G022082P06AtanP3 q11EdgeS004G022082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_21bdfba7e11ac9ee : q11EdgeS004G022082P06AtanP4 = N3.frac (50501123282689319310205396418409921857398039118263084321687829143103041) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G022082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P06AtanP4_exact : (q11EdgeS004G022082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G022082P06AtanP4 := by
  have hBridge1 : q11EdgeS004G022082P06AtanP4 = N3.frac (50501123282689319310205396418409921857398039118263084321687829143103041) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_21bdfba7e11ac9ee
  have hBridge2 : q11EdgeS004G022082P06AtanP3 = N3.frac (106530944772318593771896565076392402994554811661400881) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_8c025044144eda80
  have hBridge3 : q11EdgeS004G022082P06AtanDown = N3.frac (688513769) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (688513769 : Int) * (688513769 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (474051210102585361 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G022082P06AtanDown * q11EdgeS004G022082P06AtanDown) = N3.frac (474051210102585361) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P06AtanDown ^ 2) = (q11EdgeS004G022082P06AtanDown * q11EdgeS004G022082P06AtanDown) := pow_two q11EdgeS004G022082P06AtanDown
  have hBridge10 : (q11EdgeS004G022082P06AtanDown ^ 2) = N3.frac (474051210102585361) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (106530944772318593771896565076392402994554811661400881 : Int) * (474051210102585361 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (50501123282689319310205396418409921857398039118263084321687829143103041 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082P06AtanP3 * (q11EdgeS004G022082P06AtanDown ^ 2)) = N3.frac (50501123282689319310205396418409921857398039118263084321687829143103041) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (50501123282689319310205396418409921857398039118263084321687829143103041 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (50501123282689319310205396418409921857398039118263084321687829143103041 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082P06AtanP3 * (q11EdgeS004G022082P06AtanDown ^ 2)) = q11EdgeS004G022082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P06AtanDown ^ 2) 3 q11EdgeS004G022082P06AtanP3 q11EdgeS004G022082P06AtanP4 q11EdgeS004G022082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e88df2990a04ea0a : q11EdgeS004G022082P06AtanP5 = N3.frac (23940118603698719835939422392958581308235676775362916584667284845675045822681156121182801) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G022082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P06AtanP5_exact : (q11EdgeS004G022082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G022082P06AtanP5 := by
  have hBridge1 : q11EdgeS004G022082P06AtanP5 = N3.frac (23940118603698719835939422392958581308235676775362916584667284845675045822681156121182801) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_e88df2990a04ea0a
  have hBridge2 : q11EdgeS004G022082P06AtanP4 = N3.frac (50501123282689319310205396418409921857398039118263084321687829143103041) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_21bdfba7e11ac9ee
  have hBridge3 : q11EdgeS004G022082P06AtanDown = N3.frac (688513769) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (688513769 : Int) * (688513769 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (474051210102585361 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G022082P06AtanDown * q11EdgeS004G022082P06AtanDown) = N3.frac (474051210102585361) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P06AtanDown ^ 2) = (q11EdgeS004G022082P06AtanDown * q11EdgeS004G022082P06AtanDown) := pow_two q11EdgeS004G022082P06AtanDown
  have hBridge10 : (q11EdgeS004G022082P06AtanDown ^ 2) = N3.frac (474051210102585361) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (50501123282689319310205396418409921857398039118263084321687829143103041 : Int) * (474051210102585361 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (23940118603698719835939422392958581308235676775362916584667284845675045822681156121182801 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082P06AtanP4 * (q11EdgeS004G022082P06AtanDown ^ 2)) = N3.frac (23940118603698719835939422392958581308235676775362916584667284845675045822681156121182801) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23940118603698719835939422392958581308235676775362916584667284845675045822681156121182801 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (23940118603698719835939422392958581308235676775362916584667284845675045822681156121182801 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082P06AtanP4 * (q11EdgeS004G022082P06AtanDown ^ 2)) = q11EdgeS004G022082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P06AtanDown ^ 2) 4 q11EdgeS004G022082P06AtanP4 q11EdgeS004G022082P06AtanP5 q11EdgeS004G022082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e5fb828463667f47 : q11EdgeS004G022082P06AtanP6 = N3.frac (11348842194082794323021333781690817369365645462082897971170514532357899219830851367856901833828107387576161) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS004G022082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P06AtanP6_exact : (q11EdgeS004G022082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G022082P06AtanP6 := by
  have hBridge1 : q11EdgeS004G022082P06AtanP6 = N3.frac (11348842194082794323021333781690817369365645462082897971170514532357899219830851367856901833828107387576161) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_e5fb828463667f47
  have hBridge2 : q11EdgeS004G022082P06AtanP5 = N3.frac (23940118603698719835939422392958581308235676775362916584667284845675045822681156121182801) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_e88df2990a04ea0a
  have hBridge3 : q11EdgeS004G022082P06AtanDown = N3.frac (688513769) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (688513769 : Int) * (688513769 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (474051210102585361 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G022082P06AtanDown * q11EdgeS004G022082P06AtanDown) = N3.frac (474051210102585361) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P06AtanDown ^ 2) = (q11EdgeS004G022082P06AtanDown * q11EdgeS004G022082P06AtanDown) := pow_two q11EdgeS004G022082P06AtanDown
  have hBridge10 : (q11EdgeS004G022082P06AtanDown ^ 2) = N3.frac (474051210102585361) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23940118603698719835939422392958581308235676775362916584667284845675045822681156121182801 : Int) * (474051210102585361 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (11348842194082794323021333781690817369365645462082897971170514532357899219830851367856901833828107387576161 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082P06AtanP5 * (q11EdgeS004G022082P06AtanDown ^ 2)) = N3.frac (11348842194082794323021333781690817369365645462082897971170514532357899219830851367856901833828107387576161) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11348842194082794323021333781690817369365645462082897971170514532357899219830851367856901833828107387576161 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (11348842194082794323021333781690817369365645462082897971170514532357899219830851367856901833828107387576161 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082P06AtanP5 * (q11EdgeS004G022082P06AtanDown ^ 2)) = q11EdgeS004G022082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P06AtanDown ^ 2) 5 q11EdgeS004G022082P06AtanP5 q11EdgeS004G022082P06AtanP6 q11EdgeS004G022082P06AtanP5_exact hBridge19
def q11EdgeS004G022082P06AtanSeries : QI := ⟨((1408878893028441407739350575073704521838006743839660075277484316107046742571926570204870303151123068255973135397807014159045470704815452513387244271 : Rat) / (45045 * 2 ^ 481)), ((1408878893284226175988535046884059790101784791869019706571798254197857009594299461152895462643143530429758736611870433009755600112562137402531550481 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS004G022082P06AtanShifted : QI := ⟨((17393689545349012262822708089211339530382217252151928832434292904171159784673526177607837724064107579306664263828696850283465904722437571762595932794185075881886143 : Rat) / (4295825958251953125 * 2 ^ 481)), ((17393689545373405799250246274207784519432981921805003667618314390907790941404490298610099353115534766929728684341759652649007261537057991030803026446809881487130177 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS004G022082P06AtanPositive : QI := ⟨((24736602474019570799893063571660346962786619561009913727621916892829979693547506705141878451561413798475520609344184003970611326073057537860059619735939830216606143 : Rat) / (4295825958251953125 * 2 ^ 481)), ((24736602474043964336454706641232620380165501646297175475573773618344099201614426183930628489631487552831296047859275267640716590618127406026892520258523075469164097 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS004G022082P06AtanValue : QI := ⟨((1014063810497 : Rat) / 1099511627776), ((1014063810499 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c1e27563dd87ff79 : q11EdgeS004G022082P06AtanSeries.lo = N3.frac (1408878893028441407739350575073704521838006743839660075277484316107046742571926570204870303151123068255973135397807014159045470704815452513387244271) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G022082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_44ebecd49135e042 : q11EdgeS004G022082P06AtanSeries.hi = N3.frac (1408878893284226175988535046884059790101784791869019706571798254197857009594299461152895462643143530429758736611870433009755600112562137402531550481) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G022082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P06AtanSeries_exact : atser q11EdgeS004G022082P06AtanRatio = q11EdgeS004G022082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G022082P06AtanRatio q11EdgeS004G022082P06AtanDown q11EdgeS004G022082P06AtanUp q11EdgeS004G022082P06AtanH0 q11EdgeS004G022082P06AtanP6 q11EdgeS004G022082P06AtanSeries
    q11EdgeS004G022082P06AtanDown_exact q11EdgeS004G022082P06AtanUp_exact q11EdgeS004G022082P06AtanH0_exact q11EdgeS004G022082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082P06AtanDown = N3.frac (688513769) (137438953472) := rfl
  have hBridge5 : q11EdgeS004G022082P06AtanUp = N3.frac (5508110153) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G022082P06AtanH0 = N3.frac (8332935143008687856823789977117399015994396947343628914507413894520884521036176670564489225395858237438367214003797) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_c27cc7c205b6f695
  have hBridge7 : q11EdgeS004G022082P06AtanP6 = N3.frac (11348842194082794323021333781690817369365645462082897971170514532357899219830851367856901833828107387576161) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_e5fb828463667f47
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (688513769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 688513769 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G022082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (688513769 : Int) * (8332935143008687856823789977117399015994396947343628914507413894520884521036176670564489225395858237438367214003797 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (5737340582145465676046280006009524151979193525097656482064878318959542650792377784800227834137192872048387115719783852780893 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G022082P06AtanDown * q11EdgeS004G022082P06AtanH0) = N3.frac (5737340582145465676046280006009524151979193525097656482064878318959542650792377784800227834137192872048387115719783852780893) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (688513769 : Int) * (11348842194082794323021333781690817369365645462082897971170514532357899219830851367856901833828107387576161 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (7813834112834174217395221989438967859672605696216442672573064302343009648767899017761960934272001915556806384660809 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G022082P06AtanDown * q11EdgeS004G022082P06AtanP6) = N3.frac (7813834112834174217395221989438967859672605696216442672573064302343009648767899017761960934272001915556806384660809) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (7813834112834174217395221989438967859672605696216442672573064302343009648767899017761960934272001915556806384660809 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (7813834112834174217395221989438967859672605696216442672573064302343009648767899017761960934272001915556806384660809 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G022082P06AtanDown * q11EdgeS004G022082P06AtanP6) / (13 : Rat)) = N3.frac (7813834112834174217395221989438967859672605696216442672573064302343009648767899017761960934272001915556806384660809) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((5737340582145465676046280006009524151979193525097656482064878318959542650792377784800227834137192872048387115719783852780893 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (7813834112834174217395221989438967859672605696216442672573064302343009648767899017761960934272001915556806384660809 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (1408878893028441407739350575073704521838006743839660075277484316107046742571926570204870303151123068255973135397807014159045470704815452513387244271 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G022082P06AtanDown * q11EdgeS004G022082P06AtanH0) - ((q11EdgeS004G022082P06AtanDown * q11EdgeS004G022082P06AtanP6) / (13 : Rat))) = N3.frac (1408878893028441407739350575073704521838006743839660075277484316107046742571926570204870303151123068255973135397807014159045470704815452513387244271) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((5737340582145465676046280006009524151979193525097656482064878318959542650792377784800227834137192872048387115719783852780893 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (7813834112834174217395221989438967859672605696216442672573064302343009648767899017761960934272001915556806384660809 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (1408878893028441407739350575127854392239947571166208963664296363374577900046706517925801638766360125121934675590897403433550443979624120759086650641 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G022082P06AtanDown * q11EdgeS004G022082P06AtanH0) + ((q11EdgeS004G022082P06AtanDown * q11EdgeS004G022082P06AtanP6) / (13 : Rat))) = N3.frac (1408878893028441407739350575127854392239947571166208963664296363374577900046706517925801638766360125121934675590897403433550443979624120759086650641) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((5508110153 : Int) * 137438953472 - (688513769 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS004G022082P06AtanUp - q11EdgeS004G022082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1408878893028441407739350575127854392239947571166208963664296363374577900046706517925801638766360125121934675590897403433550443979624120759086650641 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (1408878893284226175988535046884059790101784791869019706571798254197857009594299461152895462643143530429758736611870433009755600112562137402531550481 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G022082P06AtanDown * q11EdgeS004G022082P06AtanH0) + ((q11EdgeS004G022082P06AtanDown * q11EdgeS004G022082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G022082P06AtanUp - q11EdgeS004G022082P06AtanDown)) = N3.frac (1408878893284226175988535046884059790101784791869019706571798254197857009594299461152895462643143530429758736611870433009755600112562137402531550481) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G022082P06AtanSeries.lo = N3.frac (1408878893028441407739350575073704521838006743839660075277484316107046742571926570204870303151123068255973135397807014159045470704815452513387244271) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c1e27563dd87ff79
  have hBridge52 : q11EdgeS004G022082P06AtanSeries.hi = N3.frac (1408878893284226175988535046884059790101784791869019706571798254197857009594299461152895462643143530429758736611870433009755600112562137402531550481) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_44ebecd49135e042
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1408878893028441407739350575073704521838006743839660075277484316107046742571926570204870303151123068255973135397807014159045470704815452513387244271 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (1408878893028441407739350575073704521838006743839660075277484316107046742571926570204870303151123068255973135397807014159045470704815452513387244271 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G022082P06AtanDown * q11EdgeS004G022082P06AtanH0) - ((q11EdgeS004G022082P06AtanDown * q11EdgeS004G022082P06AtanP6) / (13 : Rat))) = q11EdgeS004G022082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1408878893284226175988535046884059790101784791869019706571798254197857009594299461152895462643143530429758736611870433009755600112562137402531550481 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (1408878893284226175988535046884059790101784791869019706571798254197857009594299461152895462643143530429758736611870433009755600112562137402531550481 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G022082P06AtanDown * q11EdgeS004G022082P06AtanH0) + ((q11EdgeS004G022082P06AtanDown * q11EdgeS004G022082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G022082P06AtanUp - q11EdgeS004G022082P06AtanDown)) = q11EdgeS004G022082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e5646b437d1c8729 : q11EdgeS004G022082P06AtanShifted.lo = N3.frac (17393689545349012262822708089211339530382217252151928832434292904171159784673526177607837724064107579306664263828696850283465904722437571762595932794185075881886143) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G022082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0811003957aec131 : q11EdgeS004G022082P06AtanShifted.hi = N3.frac (17393689545373405799250246274207784519432981921805003667618314390907790941404490298610099353115534766929728684341759652649007261537057991030803026446809881487130177) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G022082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P06AtanShifted_exact : atanS q11EdgeS004G022082P06AtanReduced = q11EdgeS004G022082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G022082P06AtanReduced q11EdgeS004G022082P06AtanRatio q11EdgeS004G022082P06AtanIndex q11EdgeS004G022082P06AtanSeries q11EdgeS004G022082P06AtanShifted
    q11EdgeS004G022082P06AtanIndex_exact q11EdgeS004G022082P06AtanRatio_exact q11EdgeS004G022082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G022082P06AtanSeries.lo = N3.frac (1408878893028441407739350575073704521838006743839660075277484316107046742571926570204870303151123068255973135397807014159045470704815452513387244271) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c1e27563dd87ff79
  have hBridge9 : q11EdgeS004G022082P06AtanSeries.hi = N3.frac (1408878893284226175988535046884059790101784791869019706571798254197857009594299461152895462643143530429758736611870433009755600112562137402531550481) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_44ebecd49135e042
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (1408878893028441407739350575073704521838006743839660075277484316107046742571926570204870303151123068255973135397807014159045470704815452513387244271 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (17393689545349012262822708089211339530382217252151928832434292904171159784673526177607837724064107579306664263828696850283465904722437571762595932794185075881886143 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G022082P06AtanSeries.lo) = N3.frac (17393689545349012262822708089211339530382217252151928832434292904171159784673526177607837724064107579306664263828696850283465904722437571762595932794185075881886143) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (1408878893284226175988535046884059790101784791869019706571798254197857009594299461152895462643143530429758736611870433009755600112562137402531550481 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (17393689545373405799250246274207784519432981921805003667618314390907790941404490298610099353115534766929728684341759652649007261537057991030803026446809881487130177 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G022082P06AtanSeries.hi) = N3.frac (17393689545373405799250246274207784519432981921805003667618314390907790941404490298610099353115534766929728684341759652649007261537057991030803026446809881487130177) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G022082P06AtanShifted.lo = N3.frac (17393689545349012262822708089211339530382217252151928832434292904171159784673526177607837724064107579306664263828696850283465904722437571762595932794185075881886143) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e5646b437d1c8729
  have hBridge21 : q11EdgeS004G022082P06AtanShifted.hi = N3.frac (17393689545373405799250246274207784519432981921805003667618314390907790941404490298610099353115534766929728684341759652649007261537057991030803026446809881487130177) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0811003957aec131
  have hInt22 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (17393689545349012262822708089211339530382217252151928832434292904171159784673526177607837724064107579306664263828696850283465904722437571762595932794185075881886143 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (17393689545349012262822708089211339530382217252151928832434292904171159784673526177607837724064107579306664263828696850283465904722437571762595932794185075881886143 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G022082P06AtanSeries.lo) = q11EdgeS004G022082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (17393689545373405799250246274207784519432981921805003667618314390907790941404490298610099353115534766929728684341759652649007261537057991030803026446809881487130177 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (17393689545373405799250246274207784519432981921805003667618314390907790941404490298610099353115534766929728684341759652649007261537057991030803026446809881487130177 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G022082P06AtanSeries.hi) = q11EdgeS004G022082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G022082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_8275ff24a649fa5d : q11EdgeS004G022082P06AtanPositive.lo = N3.frac (24736602474019570799893063571660346962786619561009913727621916892829979693547506705141878451561413798475520609344184003970611326073057537860059619735939830216606143) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G022082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5a3214d7aef04c4f : q11EdgeS004G022082P06AtanPositive.hi = N3.frac (24736602474043964336454706641232620380165501646297175475573773618344099201614426183930628489631487552831296047859275267640716590618127406026892520258523075469164097) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G022082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P06AtanPositive_exact : atanP q11EdgeS004G022082P06AtanMagnitude = q11EdgeS004G022082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G022082P06AtanMagnitude q11EdgeS004G022082P06AtanReduced q11EdgeS004G022082P06AtanShifted q11EdgeS004G022082P06AtanPositive
    q11EdgeS004G022082P06AtanReduced_exact q11EdgeS004G022082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082P06AtanMagnitude = N3.frac (2031933483229340591923) (1539915045650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1539915045650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1539915045649999999999 rfl
  have hInt7 : (1 : Int) * 1539915045650000000000 < (2031933483229340591923 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 492018437579340591922 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G022082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G022082P06AtanShifted.lo = N3.frac (17393689545349012262822708089211339530382217252151928832434292904171159784673526177607837724064107579306664263828696850283465904722437571762595932794185075881886143) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e5646b437d1c8729
  have hBridge24 : q11EdgeS004G022082P06AtanShifted.hi = N3.frac (17393689545373405799250246274207784519432981921805003667618314390907790941404490298610099353115534766929728684341759652649007261537057991030803026446809881487130177) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0811003957aec131
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) - (17393689545373405799250246274207784519432981921805003667618314390907790941404490298610099353115534766929728684341759652649007261537057991030803026446809881487130177 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (24736602474019570799893063571660346962786619561009913727621916892829979693547506705141878451561413798475520609344184003970611326073057537860059619735939830216606143 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G022082P06AtanShifted.hi) = N3.frac (24736602474019570799893063571660346962786619561009913727621916892829979693547506705141878451561413798475520609344184003970611326073057537860059619735939830216606143) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) - (17393689545349012262822708089211339530382217252151928832434292904171159784673526177607837724064107579306664263828696850283465904722437571762595932794185075881886143 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (24736602474043964336454706641232620380165501646297175475573773618344099201614426183930628489631487552831296047859275267640716590618127406026892520258523075469164097 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G022082P06AtanShifted.lo) = N3.frac (24736602474043964336454706641232620380165501646297175475573773618344099201614426183930628489631487552831296047859275267640716590618127406026892520258523075469164097) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G022082P06AtanPositive.lo = N3.frac (24736602474019570799893063571660346962786619561009913727621916892829979693547506705141878451561413798475520609344184003970611326073057537860059619735939830216606143) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8275ff24a649fa5d
  have hBridge46 : q11EdgeS004G022082P06AtanPositive.hi = N3.frac (24736602474043964336454706641232620380165501646297175475573773618344099201614426183930628489631487552831296047859275267640716590618127406026892520258523075469164097) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5a3214d7aef04c4f
  have hInt47 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (24736602474019570799893063571660346962786619561009913727621916892829979693547506705141878451561413798475520609344184003970611326073057537860059619735939830216606143 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (24736602474019570799893063571660346962786619561009913727621916892829979693547506705141878451561413798475520609344184003970611326073057537860059619735939830216606143 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G022082P06AtanShifted.hi) = q11EdgeS004G022082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (24736602474043964336454706641232620380165501646297175475573773618344099201614426183930628489631487552831296047859275267640716590618127406026892520258523075469164097 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (24736602474043964336454706641232620380165501646297175475573773618344099201614426183930628489631487552831296047859275267640716590618127406026892520258523075469164097 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G022082P06AtanShifted.lo) = q11EdgeS004G022082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G022082P06AtanValue_exact : atanI q11EdgeS004G022082P06AtanArgument = q11EdgeS004G022082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G022082P06AtanArgument q11EdgeS004G022082P06AtanMagnitude q11EdgeS004G022082P06AtanPositive q11EdgeS004G022082P06AtanValue
    q11EdgeS004G022082P06AtanMagnitude_exact q11EdgeS004G022082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082P06AtanArgument = N3.frac (2031933483229340591923) (1539915045650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1539915045650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1539915045649999999999 rfl
  have hInt7 : (0 : Int) * 1539915045650000000000 ≤ (2031933483229340591923 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2031933483229340591923 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G022082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G022082P06AtanPositive.lo = N3.frac (24736602474019570799893063571660346962786619561009913727621916892829979693547506705141878451561413798475520609344184003970611326073057537860059619735939830216606143) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8275ff24a649fa5d
  have hBridge10 : q11EdgeS004G022082P06AtanPositive.hi = N3.frac (24736602474043964336454706641232620380165501646297175475573773618344099201614426183930628489631487552831296047859275267640716590618127406026892520258523075469164097) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5a3214d7aef04c4f
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1014063810497 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) ≤ (24736602474019570799893063571660346962786619561009913727621916892829979693547506705141878451561413798475520609344184003970611326073057537860059619735939830216606143 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12099525689419593521415995310545103963714093377063592159000038031077184024915203248039425203368506469802489129354990098158230393910003002227130010653690956211027968 rfl
  have hInt13 : (24736602474019570799893063571660346962786619561009913727621916892829979693547506705141878451561413798475520609344184003970611326073057537860059619735939830216606143 : Int) * 1099511627776 < ((1014063810497 : Int)+1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14721451225746092144207487816292278589852954378434078108191033526220497778814110098502778397037185791110292416734899681566930980081684927235653989346309043788972031 rfl
  have hBridge14 : (rdn q11EdgeS004G022082P06AtanPositive.lo) = N3.frac (1014063810497) 1099511627776 := root129_rdn_cert (1014063810497 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1014063810499 : Int)-1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) < (24736602474043964336454706641232620380165501646297175475573773618344099201614426183930628489631487552831296047859275267640716590618127406026892520258523075469164097 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12099525866359449446312073402896610331509470669890944243371737259834501482125949096305984807057036837337907242379351607649939883682482660941331046758311186527158271 rfl
  have hInt17 : (24736602474043964336454706641232620380165501646297175475573773618344099201614426183930628489631487552831296047859275267640716590618127406026892520258523075469164097 : Int) * 1099511627776 ≤ (1014063810499 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14721451048806236219311409723940772222057577085606726023819334297463180321603364250236218793348655423574874303710538172075221490309205268521452953241688813472841728 rfl
  have hBridge18 : (rup q11EdgeS004G022082P06AtanPositive.hi) = N3.frac (1014063810499) 1099511627776 := root129_rup_cert (1014063810499 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G022082P06AtanValue.lo = N3.frac (1014063810497) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G022082P06AtanValue.hi = N3.frac (1014063810499) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1014063810497 : Int) * 1099511627776 = (1014063810497 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G022082P06AtanPositive.lo) = q11EdgeS004G022082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1014063810499 : Int) * 1099511627776 = (1014063810499 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G022082P06AtanPositive.hi) = q11EdgeS004G022082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G022082P06 : EV := ⟨⟨((-15435172291 : Rat) / 549755813888), ((-30870344579 : Rat) / 1099511627776)⟩, ⟨((301553282013 : Rat) / 1099511627776), ((150776641007 : Rat) / 549755813888)⟩, ⟨((1014063810497 : Rat) / 1099511627776), ((1014063810499 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G022082P06AtU_exact : edge q11EdgeS004G022082P06U q11EdgeS004G022082Y = q11EdgeS004G022082P06 := by
  refine q11Edge082_exact q11EdgeS004G022082P06U q11EdgeS004G022082Y q11EdgeS004G022082P06LogArgument q11EdgeS004G022082P06AtanArgument q11EdgeS004G022082P06LogValue q11EdgeS004G022082P06AtanValue q11EdgeS004G022082P06
    q11EdgeS004G022082P06LogArgument_exact q11EdgeS004G022082P06AtanArgument_exact q11EdgeS004G022082P06LogValue_exact q11EdgeS004G022082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082P06U = N3.frac (6095800449688021775769) (5813945009834792405000) := rfl
  have hBridge5 : q11EdgeS004G022082Y = N3.frac (923949027390000000) (1162789001966958481) := rfl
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
  have hInt17 : 0 < (5813945009834792405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5813945009834792404999 rfl
  have hInt18 : (0 : Int) * 5813945009834792405000 ≤ (6095800449688021775769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6095800449688021775769 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G022082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1162789001966958481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1162789001966958480 rfl
  have hInt22 : (0 : Int) * 1162789001966958481 ≤ (923949027390000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 923949027390000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G022082P06LogValue.lo = N3.frac (301553282013) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G022082P06LogValue.hi = N3.frac (150776641007) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (301553282013 : Int) * (1099511627776 : Int) = (301553282013 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P06LogValue.lo) = N3.frac (301553282013) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (150776641007 : Int) * (549755813888 : Int) = (150776641007 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P06LogValue.hi) = N3.frac (150776641007) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G022082P06AtanValue.lo = N3.frac (1014063810497) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G022082P06AtanValue.hi = N3.frac (1014063810499) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((301553282013 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-797958345763 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P06LogValue.lo) - (1 : Rat)) = N3.frac (-797958345763) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6392500141563604926060591841280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6095800449688021775769 : Int) * (-797958345763 : Int) * (6392500141563604926060591841280000 : Int) = (-4864194842934405365628552957216747 : Int) * 5813945009834792405000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G022082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P06LogValue.lo) - (1 : Rat))) = N3.frac (-4864194842934405365628552957216747) (6392500141563604926060591841280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1162789001966958481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9988281471193132696969674752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (923949027390000000 : Int) * (1014063810497 : Int) * (9988281471193132696969674752 : Int) = (7319869307969534550881484375 : Int) * 1162789001966958481 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G022082Y * q11EdgeS004G022082P06AtanValue.lo) = N3.frac (7319869307969534550881484375) (9988281471193132696969674752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (6392500141563604926060591841280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9988281471193132696969674752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (6392500141563604926060591841280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4864194842934405365628552957216747 : Int) * 9988281471193132696969674752 + (7319869307969534550881484375 : Int) * 6392500141563604926060591841280000) * (6392500141563604926060591841280000 : Int) = (-179478485833903253064402957216747 : Int) * 6392500141563604926060591841280000 * 9988281471193132696969674752 := rfl
  have hBridge57 : ((q11EdgeS004G022082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082P06AtanValue.lo)) = N3.frac (-179478485833903253064402957216747) (6392500141563604926060591841280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((150776641007 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-398979172881 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P06LogValue.hi) - (1 : Rat)) = N3.frac (-398979172881) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (3196250070781802463030295920640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6095800449688021775769 : Int) * (-398979172881 : Int) * (3196250070781802463030295920640000 : Int) = (-2432097421464154782589432467720489 : Int) * 5813945009834792405000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G022082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P06LogValue.hi) - (1 : Rat))) = N3.frac (-2432097421464154782589432467720489) (3196250070781802463030295920640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1162789001966958481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9988281471193132696969674752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (923949027390000000 : Int) * (1014063810499 : Int) * (9988281471193132696969674752 : Int) = (7319869307983971254434453125 : Int) * 1162789001966958481 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G022082Y * q11EdgeS004G022082P06AtanValue.hi) = N3.frac (7319869307983971254434453125) (9988281471193132696969674752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3196250070781802463030295920640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9988281471193132696969674752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (3196250070781802463030295920640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2432097421464154782589432467720489 : Int) * 9988281471193132696969674752 + (7319869307983971254434453125 : Int) * 3196250070781802463030295920640000) * (3196250070781802463030295920640000 : Int) = (-89739242909283981170407467720489 : Int) * 3196250070781802463030295920640000 * 9988281471193132696969674752 := rfl
  have hBridge77 : ((q11EdgeS004G022082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082P06AtanValue.hi)) = N3.frac (-89739242909283981170407467720489) (3196250070781802463030295920640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (6392500141563604926060591841280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-30870344582 : Int) * 6392500141563604926060591841280000 ≤ (-179478485833903253064402957216747 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 545541793059746300197871527395328 rfl
  have hInt80 : (-179478485833903253064402957216747 : Int) * 1099511627776 < ((-30870344582 : Int)+1) * 6392500141563604926060591841280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5846958348503858625862720313884671 rfl
  have hBridge81 : (rdn ((q11EdgeS004G022082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082P06AtanValue.lo))) = N3.frac (-30870344582) 1099511627776 := root129_rdn_cert (-30870344582 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3196250070781802463030295920640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-30870344579 : Int)-1) * 3196250070781802463030295920640000 < (-89739242909283981170407467720489 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2310935987921497574984097554497535 rfl
  have hInt84 : (-89739242909283981170407467720489 : Int) * 1099511627776 ≤ (-30870344579 : Int) * 3196250070781802463030295920640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 885314082860304888046198366142464 rfl
  have hBridge85 : (rup ((q11EdgeS004G022082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082P06AtanValue.hi))) = N3.frac (-30870344579) 1099511627776 := root129_rup_cert (-30870344579 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G022082P06.g.lo = N3.frac (-15435172291) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-30870344582 : Int) * 549755813888 = (-15435172291 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G022082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082P06AtanValue.lo))) = q11EdgeS004G022082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G022082P06.g.hi = N3.frac (-30870344579) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-30870344579 : Int) * 1099511627776 = (-30870344579 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G022082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082P06AtanValue.hi))) = q11EdgeS004G022082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G022082P06.l.lo = N3.frac (301553282013) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (301553282013 : Int) * 1099511627776 = (301553282013 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P06LogValue.lo) = q11EdgeS004G022082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G022082P06.l.hi = N3.frac (150776641007) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (150776641007 : Int) * 549755813888 = (150776641007 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P06LogValue.hi) = q11EdgeS004G022082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G022082P06.a.lo = N3.frac (1014063810497) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1014063810497 : Int) * 1099511627776 = (1014063810497 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G022082P06AtanValue.lo = q11EdgeS004G022082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G022082P06.a.hi = N3.frac (1014063810499) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1014063810499 : Int) * 1099511627776 = (1014063810499 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G022082P06AtanValue.hi = q11EdgeS004G022082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G022082P06_exact : edge (q11EdgeS004G022082X - pinnedEdge 6) q11EdgeS004G022082Y = q11EdgeS004G022082P06 := by
  rw [q11EdgeS004G022082P06U_exact]
  exact q11EdgeS004G022082P06AtU_exact

end Li2Lean.P0.Q11Data
end
