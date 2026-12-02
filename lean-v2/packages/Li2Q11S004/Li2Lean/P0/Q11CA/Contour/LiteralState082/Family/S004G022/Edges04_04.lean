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
def q11EdgeS004G022082P04U : Rat := ((7549286702146719877019 : Rat) / 5813945009834792405000)
def q11EdgeS004G022082P04LogArgument : Rat := ((78333774841582471892321250924988470484326361 : Rat) / 33801956577382884354898591649445684025000000)
def q11EdgeS004G022082P04AtanArgument : Rat := ((7549286702146719877019 : Rat) / 4619745136950000000000)
theorem q11EdgeS004G022082P04U_exact : q11EdgeS004G022082X - pinnedEdge 4 = q11EdgeS004G022082P04U := by
  have hBridge1 : q11EdgeS004G022082X = N3.frac (11909745459522814180769) (5813945009834792405000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11909745459522814180769 : Int) * 32 - (24 : Int) * 5813945009834792405000) * (5813945009834792405000 : Int) = (7549286702146719877019 : Int) * 5813945009834792405000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G022082X - pinnedEdge 4) = N3.frac (7549286702146719877019) (5813945009834792405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G022082P04U = N3.frac (7549286702146719877019) (5813945009834792405000) := rfl
  have hInt9 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7549286702146719877019 : Int) * 5813945009834792405000 = (7549286702146719877019 : Int) * 5813945009834792405000 := rfl
  have hBridge12 : (q11EdgeS004G022082X - pinnedEdge 4) = q11EdgeS004G022082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G022082P04LogArgument_exact : q11EdgeS004G022082P04U ^ 2 + q11EdgeS004G022082Y ^ 2 = q11EdgeS004G022082P04LogArgument := by
  have hBridge1 : q11EdgeS004G022082P04U = N3.frac (7549286702146719877019) (5813945009834792405000) := rfl
  have hInt2 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7549286702146719877019 : Int) * (7549286702146719877019 : Int) * (33801956577382884354898591649445684025000000 : Int) = (56991729711209297637018750924988470484326361 : Int) * 5813945009834792405000 * 5813945009834792405000 := rfl
  have hBridge6 : (q11EdgeS004G022082P04U * q11EdgeS004G022082P04U) = N3.frac (56991729711209297637018750924988470484326361) (33801956577382884354898591649445684025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P04U ^ 2) = (q11EdgeS004G022082P04U * q11EdgeS004G022082P04U) := pow_two q11EdgeS004G022082P04U
  have hBridge8 : (q11EdgeS004G022082P04U ^ 2) = N3.frac (56991729711209297637018750924988470484326361) (33801956577382884354898591649445684025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((56991729711209297637018750924988470484326361 : Int) * 1352078263095315374195943665977827361 + (853681805214926970212100000000000000 : Int) * 33801956577382884354898591649445684025000000) * (33801956577382884354898591649445684025000000 : Int) = (78333774841582471892321250924988470484326361 : Int) * 33801956577382884354898591649445684025000000 * 1352078263095315374195943665977827361 := rfl
  have hBridge21 : ((q11EdgeS004G022082P04U ^ 2) + (q11EdgeS004G022082Y ^ 2)) = N3.frac (78333774841582471892321250924988470484326361) (33801956577382884354898591649445684025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G022082P04LogArgument = N3.frac (78333774841582471892321250924988470484326361) (33801956577382884354898591649445684025000000) := rfl
  have hInt23 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (78333774841582471892321250924988470484326361 : Int) * 33801956577382884354898591649445684025000000 = (78333774841582471892321250924988470484326361 : Int) * 33801956577382884354898591649445684025000000 := rfl
  have hBridge26 : ((q11EdgeS004G022082P04U ^ 2) + (q11EdgeS004G022082Y ^ 2)) = q11EdgeS004G022082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G022082P04AtanArgument_exact : q11EdgeS004G022082P04U / q11EdgeS004G022082Y = q11EdgeS004G022082P04AtanArgument := by
  have hBridge1 : q11EdgeS004G022082P04U = N3.frac (7549286702146719877019) (5813945009834792405000) := rfl
  have hBridge2 : q11EdgeS004G022082Y = N3.frac (923949027390000000) (1162789001966958481) := rfl
  have hInt3 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1162789001966958481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4619745136950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (923949027390000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7549286702146719877019 : Int) * 1162789001966958481 * (4619745136950000000000 : Int) = (7549286702146719877019 : Int) * 5813945009834792405000 * (923949027390000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G022082P04U / q11EdgeS004G022082Y) = N3.frac (7549286702146719877019) (4619745136950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G022082P04AtanArgument = N3.frac (7549286702146719877019) (4619745136950000000000) := rfl
  have hInt10 : (4619745136950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4619745136950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7549286702146719877019 : Int) * 4619745136950000000000 = (7549286702146719877019 : Int) * 4619745136950000000000 := rfl
  have hBridge13 : (q11EdgeS004G022082P04U / q11EdgeS004G022082Y) = q11EdgeS004G022082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G022082P04LogK : Int := 1
def q11EdgeS004G022082P04LogDown : Rat := ((1274022349693 : Rat) / 1099511627776)
def q11EdgeS004G022082P04LogUp : Rat := ((637011174847 : Rat) / 549755813888)
def q11EdgeS004G022082P04LogY : Rat := ((174510721917 : Rat) / 2373533977469)
theorem q11EdgeS004G022082P04LogK_exact : logRed q11EdgeS004G022082P04LogArgument = q11EdgeS004G022082P04LogK := by
  have hBridge1 : q11EdgeS004G022082P04LogArgument = N3.frac (78333774841582471892321250924988470484326361) (33801956577382884354898591649445684025000000) := rfl
  have hInt2 : (33801956577382884354898591649445684025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2970871002590808624664775614545217759627241 : Int) * 78333774841582471892321250924988470484326361 + (-6884794957580916575218354303193160044769934 : Int) * 33801956577382884354898591649445684025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G022082P04LogArgument.num = (78333774841582471892321250924988470484326361 : Int) ∧ q11EdgeS004G022082P04LogArgument.den = (33801956577382884354898591649445684025000000 : Nat) := N3.canonical hInt2 (2970871002590808624664775614545217759627241) (-6884794957580916575218354303193160044769934) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 78333774841582471892321250924988470484326361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (78333774841582471892321250924988470484326361 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 78333774841582471892321250924988470484326361 = 145 := N3.log2 hInt5 hInt6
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
  have hInt21 : (78333774841582471892321250924988470484326361 : Int) * 1 * (67603913154765768709797183298891368050000000 : Int) = (78333774841582471892321250924988470484326361 : Int) * 33801956577382884354898591649445684025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G022082P04LogArgument / pow2z (1 : Int)) = N3.frac (78333774841582471892321250924988470484326361) (67603913154765768709797183298891368050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (78333774841582471892321250924988470484326361 : Int) * 3 ≤ (4 : Int) * 67603913154765768709797183298891368050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35414328094315659162224980420600060747020917 rfl
  have hBridge42 : (q11EdgeS004G022082P04LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (67603913154765768709797183298891368050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67603913154765768709797183298891368049999999 rfl
  have hInt45 : (2 : Int) * 67603913154765768709797183298891368050000000 ≤ (78333774841582471892321250924988470484326361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 99793498215215878257369386177182675352979083 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G022082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G022082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G022082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 78333774841582471892321250924988470484326361 : Int) - (Nat.log2 33801956577382884354898591649445684025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G022082P04LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G022082P04LogDown_exact : rdn (q11EdgeS004G022082P04LogArgument / pow2z q11EdgeS004G022082P04LogK) = q11EdgeS004G022082P04LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G022082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G022082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G022082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P04LogArgument = N3.frac (78333774841582471892321250924988470484326361) (33801956577382884354898591649445684025000000) := rfl
  have hInt10 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (67603913154765768709797183298891368050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (78333774841582471892321250924988470484326361 : Int) * 1 * (67603913154765768709797183298891368050000000 : Int) = (78333774841582471892321250924988470484326361 : Int) * 33801956577382884354898591649445684025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082P04LogArgument / pow2z q11EdgeS004G022082P04LogK) = N3.frac (78333774841582471892321250924988470484326361) (67603913154765768709797183298891368050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (67603913154765768709797183298891368050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1274022349693 : Int) * 67603913154765768709797183298891368050000000 ≤ (78333774841582471892321250924988470484326361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30823189376721103724021011237940769286603136 rfl
  have hInt18 : (78333774841582471892321250924988470484326361 : Int) * 1099511627776 < ((1274022349693 : Int)+1) * 67603913154765768709797183298891368050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36780723778044664985776172060950598763396863 rfl
  have hBridge19 : (rdn (q11EdgeS004G022082P04LogArgument / pow2z q11EdgeS004G022082P04LogK)) = N3.frac (1274022349693) 1099511627776 := root129_rdn_cert (1274022349693 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G022082P04LogDown = N3.frac (1274022349693) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1274022349693 : Int) * 1099511627776 = (1274022349693 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G022082P04LogArgument / pow2z q11EdgeS004G022082P04LogK)) = q11EdgeS004G022082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G022082P04LogUp_exact : rup (q11EdgeS004G022082P04LogArgument / pow2z q11EdgeS004G022082P04LogK) = q11EdgeS004G022082P04LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G022082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G022082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G022082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P04LogArgument = N3.frac (78333774841582471892321250924988470484326361) (33801956577382884354898591649445684025000000) := rfl
  have hInt10 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (67603913154765768709797183298891368050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (78333774841582471892321250924988470484326361 : Int) * 1 * (67603913154765768709797183298891368050000000 : Int) = (78333774841582471892321250924988470484326361 : Int) * 33801956577382884354898591649445684025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082P04LogArgument / pow2z q11EdgeS004G022082P04LogK) = N3.frac (78333774841582471892321250924988470484326361) (67603913154765768709797183298891368050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (67603913154765768709797183298891368050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1274022349694 : Int)-1) * 67603913154765768709797183298891368050000000 < (78333774841582471892321250924988470484326361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30823189376721103724021011237940769286603135 rfl
  have hInt18 : (78333774841582471892321250924988470484326361 : Int) * 1099511627776 ≤ (1274022349694 : Int) * 67603913154765768709797183298891368050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36780723778044664985776172060950598763396864 rfl
  have hBridge19 : (rup (q11EdgeS004G022082P04LogArgument / pow2z q11EdgeS004G022082P04LogK)) = N3.frac (1274022349694) 1099511627776 := root129_rup_cert (1274022349694 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G022082P04LogUp = N3.frac (637011174847) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1274022349694 : Int) * 549755813888 = (637011174847 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G022082P04LogArgument / pow2z q11EdgeS004G022082P04LogK)) = q11EdgeS004G022082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G022082P04LogY_exact : logCoordinate q11EdgeS004G022082P04LogDown = q11EdgeS004G022082P04LogY := by
  have hBridge1 : q11EdgeS004G022082P04LogDown = N3.frac (1274022349693) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1274022349693 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (174510721917 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G022082P04LogDown - (1 : Rat)) = N3.frac (174510721917) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1274022349693 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2373533977469 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G022082P04LogDown + (1 : Rat)) = N3.frac (2373533977469) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2373533977469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2373533977469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (174510721917 : Int) * 1099511627776 * (2373533977469 : Int) = (174510721917 : Int) * 1099511627776 * (2373533977469 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G022082P04LogDown - (1 : Rat)) / (q11EdgeS004G022082P04LogDown + (1 : Rat))) = N3.frac (174510721917) (2373533977469) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G022082P04LogDown = ((q11EdgeS004G022082P04LogDown - (1 : Rat)) / (q11EdgeS004G022082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G022082P04LogDown = N3.frac (174510721917) (2373533977469) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G022082P04LogY = N3.frac (174510721917) (2373533977469) := rfl
  have hInt23 : (2373533977469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2373533977469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (174510721917 : Int) * 2373533977469 = (174510721917 : Int) * 2373533977469 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G022082P04LogDown = q11EdgeS004G022082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G022082P04LogH0 : Rat := ((312681090039203762822710598041359071435455813505982762666964575188990556789234501230153841771697497139652006200382367249688756 : Rat) / 312116853693182664417874846104845767989197929601246410446770998287370587883307960201745071161651851654204017008777224356319055)
def q11EdgeS004G022082P04LogH1 : Rat := ((55582500793539047410848048378503463358801432531704862137892533244184730885361831567018947796214743927 : Rat) / 166206333421524389846610843967820909571121525542567338991286737557454433253456884404538876643312877765)
def q11EdgeS004G022082P04LogH2 : Rat := ((1974449990572308378069779090686908221300718862362151047631201908953033050016 : Rat) / 9834117839219579204883319164314376021763798196446988914361273130983695127455)
def q11EdgeS004G022082P04LogH3 : Rat := ((350594161754365522182290556126828470295185437799015 : Rat) / 2443838697816772114240136291609087549659983058241117)
def q11EdgeS004G022082P04LogH4 : Rat := ((62244384892773857933499572 : Rat) / 557732690677781328564950139)
def q11EdgeS004G022082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G022082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G022082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G022082P04LogP1 : Rat := ((30453992063992504154889 : Rat) / 5633663542199811399645961)
def q11EdgeS004G022082P04LogP2 : Rat := ((927445632633718423280953321789485928102602321 : Rat) / 31738164906711326158962808981936201943636143613521)
def q11EdgeS004G022082P04LogP3 : Rat := ((28244421936011768292597649543834541570539770733616609354885754897369 : Rat) / 178802142531265076452423984805715927668432694480854343897477693290612638681)
def q11EdgeS004G022082P04LogP4 : Rat := ((860155401491358191581293574184795816209473030589315222510194298326543443229805012274587041 : Rat) / 1007311111645602362706732387683763088309827427530711145401737803378511716687617481239629555414017441)
def q11EdgeS004G022082P04LogP5 : Rat := ((26195165770818108539337136879668852615506585417659567996551622048375111583592945275927233095540500865739176193449 : Rat) / 5674851885330593898506815383724468508894507810931752917214018150679465234241962912759001293848215484621891218341404079205801)
def q11EdgeS004G022082P04LogP6 : Rat := ((797747370499462765339188776888552102871962992084965684619560209861713748720863595653816292286407917459615036629876632517465167723122161 : Rat) / 31970206173770831561216920608874824970016160233860142411453464470777316013460577595783319577764184060929549476271180063136253290588591627133457419761)
theorem q11EdgeS004G022082P04LogH6_exact : hsum (q11EdgeS004G022082P04LogY ^ 2) 6 0 = q11EdgeS004G022082P04LogH6 := by
  have hBridge1 : q11EdgeS004G022082P04LogY = N3.frac (174510721917) (2373533977469) := rfl
  have hInt2 : (2373533977469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2373533977469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5633663542199811399645961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (174510721917 : Int) * (174510721917 : Int) * (5633663542199811399645961 : Int) = (30453992063992504154889 : Int) * 2373533977469 * 2373533977469 := rfl
  have hBridge6 : (q11EdgeS004G022082P04LogY * q11EdgeS004G022082P04LogY) = N3.frac (30453992063992504154889) (5633663542199811399645961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P04LogY ^ 2) = (q11EdgeS004G022082P04LogY * q11EdgeS004G022082P04LogY) := pow_two q11EdgeS004G022082P04LogY
  have hBridge8 : (q11EdgeS004G022082P04LogY ^ 2) = N3.frac (30453992063992504154889) (5633663542199811399645961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G022082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G022082P04LogH5_exact : hsum (q11EdgeS004G022082P04LogY ^ 2) 5 1 = q11EdgeS004G022082P04LogH5 := by
  have hBridge1 : q11EdgeS004G022082P04LogY = N3.frac (174510721917) (2373533977469) := rfl
  have hInt2 : (2373533977469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2373533977469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5633663542199811399645961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (174510721917 : Int) * (174510721917 : Int) * (5633663542199811399645961 : Int) = (30453992063992504154889 : Int) * 2373533977469 * 2373533977469 := rfl
  have hBridge6 : (q11EdgeS004G022082P04LogY * q11EdgeS004G022082P04LogY) = N3.frac (30453992063992504154889) (5633663542199811399645961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P04LogY ^ 2) = (q11EdgeS004G022082P04LogY * q11EdgeS004G022082P04LogY) := pow_two q11EdgeS004G022082P04LogY
  have hBridge8 : (q11EdgeS004G022082P04LogY ^ 2) = N3.frac (30453992063992504154889) (5633663542199811399645961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5633663542199811399645961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30453992063992504154889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5633663542199811399645961 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G022082P04LogY ^ 2) * q11EdgeS004G022082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G022082P04LogY ^ 2) * q11EdgeS004G022082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G022082P04LogY ^ 2) * q11EdgeS004G022082P04LogH6)) = q11EdgeS004G022082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082P04LogY ^ 2) 5 0 q11EdgeS004G022082P04LogH6 q11EdgeS004G022082P04LogH5 q11EdgeS004G022082P04LogH6_exact hBridge32
theorem q11EdgeS004G022082P04LogH4_exact : hsum (q11EdgeS004G022082P04LogY ^ 2) 4 2 = q11EdgeS004G022082P04LogH4 := by
  have hBridge1 : q11EdgeS004G022082P04LogY = N3.frac (174510721917) (2373533977469) := rfl
  have hInt2 : (2373533977469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2373533977469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5633663542199811399645961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (174510721917 : Int) * (174510721917 : Int) * (5633663542199811399645961 : Int) = (30453992063992504154889 : Int) * 2373533977469 * 2373533977469 := rfl
  have hBridge6 : (q11EdgeS004G022082P04LogY * q11EdgeS004G022082P04LogY) = N3.frac (30453992063992504154889) (5633663542199811399645961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P04LogY ^ 2) = (q11EdgeS004G022082P04LogY * q11EdgeS004G022082P04LogY) := pow_two q11EdgeS004G022082P04LogY
  have hBridge8 : (q11EdgeS004G022082P04LogY ^ 2) = N3.frac (30453992063992504154889) (5633663542199811399645961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P04LogH4 = N3.frac (62244384892773857933499572) (557732690677781328564950139) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5633663542199811399645961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61970298964197925396105571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30453992063992504154889 : Int) * (1 : Int) * (61970298964197925396105571 : Int) = (30453992063992504154889 : Int) * 5633663542199811399645961 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G022082P04LogY ^ 2) * q11EdgeS004G022082P04LogH5) = N3.frac (30453992063992504154889) (61970298964197925396105571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61970298964197925396105571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (557732690677781328564950139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61970298964197925396105571 + (30453992063992504154889 : Int) * 9) * (557732690677781328564950139 : Int) = (62244384892773857933499572 : Int) * 9 * 61970298964197925396105571 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G022082P04LogY ^ 2) * q11EdgeS004G022082P04LogH5)) = N3.frac (62244384892773857933499572) (557732690677781328564950139) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (557732690677781328564950139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (557732690677781328564950139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62244384892773857933499572 : Int) * 557732690677781328564950139 = (62244384892773857933499572 : Int) * 557732690677781328564950139 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G022082P04LogY ^ 2) * q11EdgeS004G022082P04LogH5)) = q11EdgeS004G022082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082P04LogY ^ 2) 4 1 q11EdgeS004G022082P04LogH5 q11EdgeS004G022082P04LogH4 q11EdgeS004G022082P04LogH5_exact hBridge32
theorem q11EdgeS004G022082P04LogH3_exact : hsum (q11EdgeS004G022082P04LogY ^ 2) 3 3 = q11EdgeS004G022082P04LogH3 := by
  have hBridge1 : q11EdgeS004G022082P04LogY = N3.frac (174510721917) (2373533977469) := rfl
  have hInt2 : (2373533977469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2373533977469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5633663542199811399645961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (174510721917 : Int) * (174510721917 : Int) * (5633663542199811399645961 : Int) = (30453992063992504154889 : Int) * 2373533977469 * 2373533977469 := rfl
  have hBridge6 : (q11EdgeS004G022082P04LogY * q11EdgeS004G022082P04LogY) = N3.frac (30453992063992504154889) (5633663542199811399645961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P04LogY ^ 2) = (q11EdgeS004G022082P04LogY * q11EdgeS004G022082P04LogY) := pow_two q11EdgeS004G022082P04LogY
  have hBridge8 : (q11EdgeS004G022082P04LogY ^ 2) = N3.frac (30453992063992504154889) (5633663542199811399645961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P04LogH3 = N3.frac (350594161754365522182290556126828470295185437799015) (2443838697816772114240136291609087549659983058241117) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082P04LogH4 = N3.frac (62244384892773857933499572) (557732690677781328564950139) := rfl
  have hInt19 : (5633663542199811399645961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (557732690677781328564950139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (349119813973824587748590898801298221379997579748731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30453992063992504154889 : Int) * (62244384892773857933499572 : Int) * (349119813973824587748590898801298221379997579748731 : Int) = (210621111505847776242808189361464130741122578612 : Int) * 5633663542199811399645961 * 557732690677781328564950139 := rfl
  have hBridge23 : ((q11EdgeS004G022082P04LogY ^ 2) * q11EdgeS004G022082P04LogH4) = N3.frac (210621111505847776242808189361464130741122578612) (349119813973824587748590898801298221379997579748731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (349119813973824587748590898801298221379997579748731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2443838697816772114240136291609087549659983058241117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 349119813973824587748590898801298221379997579748731 + (210621111505847776242808189361464130741122578612 : Int) * 7) * (2443838697816772114240136291609087549659983058241117 : Int) = (350594161754365522182290556126828470295185437799015 : Int) * 7 * 349119813973824587748590898801298221379997579748731 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G022082P04LogY ^ 2) * q11EdgeS004G022082P04LogH4)) = N3.frac (350594161754365522182290556126828470295185437799015) (2443838697816772114240136291609087549659983058241117) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2443838697816772114240136291609087549659983058241117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2443838697816772114240136291609087549659983058241117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (350594161754365522182290556126828470295185437799015 : Int) * 2443838697816772114240136291609087549659983058241117 = (350594161754365522182290556126828470295185437799015 : Int) * 2443838697816772114240136291609087549659983058241117 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G022082P04LogY ^ 2) * q11EdgeS004G022082P04LogH4)) = q11EdgeS004G022082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082P04LogY ^ 2) 3 2 q11EdgeS004G022082P04LogH4 q11EdgeS004G022082P04LogH3 q11EdgeS004G022082P04LogH4_exact hBridge32
theorem q11EdgeS004G022082P04LogH2_exact : hsum (q11EdgeS004G022082P04LogY ^ 2) 2 4 = q11EdgeS004G022082P04LogH2 := by
  have hBridge1 : q11EdgeS004G022082P04LogY = N3.frac (174510721917) (2373533977469) := rfl
  have hInt2 : (2373533977469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2373533977469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5633663542199811399645961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (174510721917 : Int) * (174510721917 : Int) * (5633663542199811399645961 : Int) = (30453992063992504154889 : Int) * 2373533977469 * 2373533977469 := rfl
  have hBridge6 : (q11EdgeS004G022082P04LogY * q11EdgeS004G022082P04LogY) = N3.frac (30453992063992504154889) (5633663542199811399645961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P04LogY ^ 2) = (q11EdgeS004G022082P04LogY * q11EdgeS004G022082P04LogY) := pow_two q11EdgeS004G022082P04LogY
  have hBridge8 : (q11EdgeS004G022082P04LogY ^ 2) = N3.frac (30453992063992504154889) (5633663542199811399645961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P04LogH2 = N3.frac (1974449990572308378069779090686908221300718862362151047631201908953033050016) (9834117839219579204883319164314376021763798196446988914361273130983695127455) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082P04LogH3 = N3.frac (350594161754365522182290556126828470295185437799015) (2443838697816772114240136291609087549659983058241117) := rfl
  have hInt19 : (5633663542199811399645961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2443838697816772114240136291609087549659983058241117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1966823567843915840976663832862875204352759639289397782872254626196739025491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30453992063992504154889 : Int) * (350594161754365522182290556126828470295185437799015 : Int) * (1966823567843915840976663832862875204352759639289397782872254626196739025491 : Int) = (1525284545678507418623051564806603389591844614550652951789456551258804905 : Int) * 5633663542199811399645961 * 2443838697816772114240136291609087549659983058241117 := rfl
  have hBridge23 : ((q11EdgeS004G022082P04LogY ^ 2) * q11EdgeS004G022082P04LogH3) = N3.frac (1525284545678507418623051564806603389591844614550652951789456551258804905) (1966823567843915840976663832862875204352759639289397782872254626196739025491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1966823567843915840976663832862875204352759639289397782872254626196739025491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9834117839219579204883319164314376021763798196446988914361273130983695127455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1966823567843915840976663832862875204352759639289397782872254626196739025491 + (1525284545678507418623051564806603389591844614550652951789456551258804905 : Int) * 5) * (9834117839219579204883319164314376021763798196446988914361273130983695127455 : Int) = (1974449990572308378069779090686908221300718862362151047631201908953033050016 : Int) * 5 * 1966823567843915840976663832862875204352759639289397782872254626196739025491 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G022082P04LogY ^ 2) * q11EdgeS004G022082P04LogH3)) = N3.frac (1974449990572308378069779090686908221300718862362151047631201908953033050016) (9834117839219579204883319164314376021763798196446988914361273130983695127455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9834117839219579204883319164314376021763798196446988914361273130983695127455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9834117839219579204883319164314376021763798196446988914361273130983695127455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1974449990572308378069779090686908221300718862362151047631201908953033050016 : Int) * 9834117839219579204883319164314376021763798196446988914361273130983695127455 = (1974449990572308378069779090686908221300718862362151047631201908953033050016 : Int) * 9834117839219579204883319164314376021763798196446988914361273130983695127455 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G022082P04LogY ^ 2) * q11EdgeS004G022082P04LogH3)) = q11EdgeS004G022082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082P04LogY ^ 2) 2 3 q11EdgeS004G022082P04LogH3 q11EdgeS004G022082P04LogH2 q11EdgeS004G022082P04LogH3_exact hBridge32
theorem q11EdgeS004G022082P04LogH1_exact : hsum (q11EdgeS004G022082P04LogY ^ 2) 1 5 = q11EdgeS004G022082P04LogH1 := by
  have hBridge1 : q11EdgeS004G022082P04LogY = N3.frac (174510721917) (2373533977469) := rfl
  have hInt2 : (2373533977469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2373533977469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5633663542199811399645961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (174510721917 : Int) * (174510721917 : Int) * (5633663542199811399645961 : Int) = (30453992063992504154889 : Int) * 2373533977469 * 2373533977469 := rfl
  have hBridge6 : (q11EdgeS004G022082P04LogY * q11EdgeS004G022082P04LogY) = N3.frac (30453992063992504154889) (5633663542199811399645961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P04LogY ^ 2) = (q11EdgeS004G022082P04LogY * q11EdgeS004G022082P04LogY) := pow_two q11EdgeS004G022082P04LogY
  have hBridge8 : (q11EdgeS004G022082P04LogY ^ 2) = N3.frac (30453992063992504154889) (5633663542199811399645961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P04LogH1 = N3.frac (55582500793539047410848048378503463358801432531704862137892533244184730885361831567018947796214743927) (166206333421524389846610843967820909571121525542567338991286737557454433253456884404538876643312877765) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082P04LogH2 = N3.frac (1974449990572308378069779090686908221300718862362151047631201908953033050016) (9834117839219579204883319164314376021763798196446988914361273130983695127455) := rfl
  have hInt19 : (5633663542199811399645961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9834117839219579204883319164314376021763798196446988914361273130983695127455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55402111140508129948870281322606969857040508514189112997095579185818144417818961468179625547770959255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30453992063992504154889 : Int) * (1974449990572308378069779090686908221300718862362151047631201908953033050016 : Int) * (55402111140508129948870281322606969857040508514189112997095579185818144417818961468179625547770959255 : Int) = (60129884343639153992589018632164500586974672505249713598984686122195489180956699613107416147928224 : Int) * 5633663542199811399645961 * 9834117839219579204883319164314376021763798196446988914361273130983695127455 := rfl
  have hBridge23 : ((q11EdgeS004G022082P04LogY ^ 2) * q11EdgeS004G022082P04LogH2) = N3.frac (60129884343639153992589018632164500586974672505249713598984686122195489180956699613107416147928224) (55402111140508129948870281322606969857040508514189112997095579185818144417818961468179625547770959255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55402111140508129948870281322606969857040508514189112997095579185818144417818961468179625547770959255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (166206333421524389846610843967820909571121525542567338991286737557454433253456884404538876643312877765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55402111140508129948870281322606969857040508514189112997095579185818144417818961468179625547770959255 + (60129884343639153992589018632164500586974672505249713598984686122195489180956699613107416147928224 : Int) * 3) * (166206333421524389846610843967820909571121525542567338991286737557454433253456884404538876643312877765 : Int) = (55582500793539047410848048378503463358801432531704862137892533244184730885361831567018947796214743927 : Int) * 3 * 55402111140508129948870281322606969857040508514189112997095579185818144417818961468179625547770959255 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G022082P04LogY ^ 2) * q11EdgeS004G022082P04LogH2)) = N3.frac (55582500793539047410848048378503463358801432531704862137892533244184730885361831567018947796214743927) (166206333421524389846610843967820909571121525542567338991286737557454433253456884404538876643312877765) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (166206333421524389846610843967820909571121525542567338991286737557454433253456884404538876643312877765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (166206333421524389846610843967820909571121525542567338991286737557454433253456884404538876643312877765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55582500793539047410848048378503463358801432531704862137892533244184730885361831567018947796214743927 : Int) * 166206333421524389846610843967820909571121525542567338991286737557454433253456884404538876643312877765 = (55582500793539047410848048378503463358801432531704862137892533244184730885361831567018947796214743927 : Int) * 166206333421524389846610843967820909571121525542567338991286737557454433253456884404538876643312877765 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G022082P04LogY ^ 2) * q11EdgeS004G022082P04LogH2)) = q11EdgeS004G022082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082P04LogY ^ 2) 1 4 q11EdgeS004G022082P04LogH2 q11EdgeS004G022082P04LogH1 q11EdgeS004G022082P04LogH2_exact hBridge32
theorem q11EdgeS004G022082P04LogH0_exact : hsum (q11EdgeS004G022082P04LogY ^ 2) 0 6 = q11EdgeS004G022082P04LogH0 := by
  have hBridge1 : q11EdgeS004G022082P04LogY = N3.frac (174510721917) (2373533977469) := rfl
  have hInt2 : (2373533977469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2373533977469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5633663542199811399645961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (174510721917 : Int) * (174510721917 : Int) * (5633663542199811399645961 : Int) = (30453992063992504154889 : Int) * 2373533977469 * 2373533977469 := rfl
  have hBridge6 : (q11EdgeS004G022082P04LogY * q11EdgeS004G022082P04LogY) = N3.frac (30453992063992504154889) (5633663542199811399645961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P04LogY ^ 2) = (q11EdgeS004G022082P04LogY * q11EdgeS004G022082P04LogY) := pow_two q11EdgeS004G022082P04LogY
  have hBridge8 : (q11EdgeS004G022082P04LogY ^ 2) = N3.frac (30453992063992504154889) (5633663542199811399645961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P04LogH0 = N3.frac (312681090039203762822710598041359071435455813505982762666964575188990556789234501230153841771697497139652006200382367249688756) (312116853693182664417874846104845767989197929601246410446770998287370587883307960201745071161651851654204017008777224356319055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082P04LogH1 = N3.frac (55582500793539047410848048378503463358801432531704862137892533244184730885361831567018947796214743927) (166206333421524389846610843967820909571121525542567338991286737557454433253456884404538876643312877765) := rfl
  have hInt19 : (5633663542199811399645961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (166206333421524389846610843967820909571121525542567338991286737557454433253456884404538876643312877765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (312116853693182664417874846104845767989197929601246410446770998287370587883307960201745071161651851654204017008777224356319055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30453992063992504154889 : Int) * (55582500793539047410848048378503463358801432531704862137892533244184730885361831567018947796214743927 : Int) * (312116853693182664417874846104845767989197929601246410446770998287370587883307960201745071161651851654204017008777224356319055 : Int) = (564236346021098404835751936513303446257883904736352220193576901619968905926541028408770610045645485447989191605142893369701 : Int) * 5633663542199811399645961 * 166206333421524389846610843967820909571121525542567338991286737557454433253456884404538876643312877765 := rfl
  have hBridge23 : ((q11EdgeS004G022082P04LogY ^ 2) * q11EdgeS004G022082P04LogH1) = N3.frac (564236346021098404835751936513303446257883904736352220193576901619968905926541028408770610045645485447989191605142893369701) (312116853693182664417874846104845767989197929601246410446770998287370587883307960201745071161651851654204017008777224356319055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (312116853693182664417874846104845767989197929601246410446770998287370587883307960201745071161651851654204017008777224356319055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (312116853693182664417874846104845767989197929601246410446770998287370587883307960201745071161651851654204017008777224356319055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 312116853693182664417874846104845767989197929601246410446770998287370587883307960201745071161651851654204017008777224356319055 + (564236346021098404835751936513303446257883904736352220193576901619968905926541028408770610045645485447989191605142893369701 : Int) * 1) * (312116853693182664417874846104845767989197929601246410446770998287370587883307960201745071161651851654204017008777224356319055 : Int) = (312681090039203762822710598041359071435455813505982762666964575188990556789234501230153841771697497139652006200382367249688756 : Int) * 1 * 312116853693182664417874846104845767989197929601246410446770998287370587883307960201745071161651851654204017008777224356319055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G022082P04LogY ^ 2) * q11EdgeS004G022082P04LogH1)) = N3.frac (312681090039203762822710598041359071435455813505982762666964575188990556789234501230153841771697497139652006200382367249688756) (312116853693182664417874846104845767989197929601246410446770998287370587883307960201745071161651851654204017008777224356319055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (312116853693182664417874846104845767989197929601246410446770998287370587883307960201745071161651851654204017008777224356319055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (312116853693182664417874846104845767989197929601246410446770998287370587883307960201745071161651851654204017008777224356319055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (312681090039203762822710598041359071435455813505982762666964575188990556789234501230153841771697497139652006200382367249688756 : Int) * 312116853693182664417874846104845767989197929601246410446770998287370587883307960201745071161651851654204017008777224356319055 = (312681090039203762822710598041359071435455813505982762666964575188990556789234501230153841771697497139652006200382367249688756 : Int) * 312116853693182664417874846104845767989197929601246410446770998287370587883307960201745071161651851654204017008777224356319055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G022082P04LogY ^ 2) * q11EdgeS004G022082P04LogH1)) = q11EdgeS004G022082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082P04LogY ^ 2) 0 5 q11EdgeS004G022082P04LogH1 q11EdgeS004G022082P04LogH0 q11EdgeS004G022082P04LogH1_exact hBridge32
theorem q11EdgeS004G022082P04LogP0_exact : (q11EdgeS004G022082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G022082P04LogP0 := by
  have hBridge1 : q11EdgeS004G022082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G022082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G022082P04LogP1_exact : (q11EdgeS004G022082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G022082P04LogP1 := by
  have hBridge1 : q11EdgeS004G022082P04LogP1 = N3.frac (30453992063992504154889) (5633663542199811399645961) := rfl
  have hBridge2 : q11EdgeS004G022082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G022082P04LogY = N3.frac (174510721917) (2373533977469) := rfl
  have hInt4 : (2373533977469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2373533977469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5633663542199811399645961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (174510721917 : Int) * (174510721917 : Int) * (5633663542199811399645961 : Int) = (30453992063992504154889 : Int) * 2373533977469 * 2373533977469 := rfl
  have hBridge8 : (q11EdgeS004G022082P04LogY * q11EdgeS004G022082P04LogY) = N3.frac (30453992063992504154889) (5633663542199811399645961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P04LogY ^ 2) = (q11EdgeS004G022082P04LogY * q11EdgeS004G022082P04LogY) := pow_two q11EdgeS004G022082P04LogY
  have hBridge10 : (q11EdgeS004G022082P04LogY ^ 2) = N3.frac (30453992063992504154889) (5633663542199811399645961) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5633663542199811399645961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5633663542199811399645961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (30453992063992504154889 : Int) * (5633663542199811399645961 : Int) = (30453992063992504154889 : Int) * 1 * 5633663542199811399645961 := rfl
  have hBridge15 : (q11EdgeS004G022082P04LogP0 * (q11EdgeS004G022082P04LogY ^ 2)) = N3.frac (30453992063992504154889) (5633663542199811399645961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5633663542199811399645961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5633663542199811399645961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30453992063992504154889 : Int) * 5633663542199811399645961 = (30453992063992504154889 : Int) * 5633663542199811399645961 := rfl
  have hBridge19 : (q11EdgeS004G022082P04LogP0 * (q11EdgeS004G022082P04LogY ^ 2)) = q11EdgeS004G022082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P04LogY ^ 2) 0 q11EdgeS004G022082P04LogP0 q11EdgeS004G022082P04LogP1 q11EdgeS004G022082P04LogP0_exact hBridge19
theorem q11EdgeS004G022082P04LogP2_exact : (q11EdgeS004G022082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G022082P04LogP2 := by
  have hBridge1 : q11EdgeS004G022082P04LogP2 = N3.frac (927445632633718423280953321789485928102602321) (31738164906711326158962808981936201943636143613521) := rfl
  have hBridge2 : q11EdgeS004G022082P04LogP1 = N3.frac (30453992063992504154889) (5633663542199811399645961) := rfl
  have hBridge3 : q11EdgeS004G022082P04LogY = N3.frac (174510721917) (2373533977469) := rfl
  have hInt4 : (2373533977469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2373533977469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5633663542199811399645961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (174510721917 : Int) * (174510721917 : Int) * (5633663542199811399645961 : Int) = (30453992063992504154889 : Int) * 2373533977469 * 2373533977469 := rfl
  have hBridge8 : (q11EdgeS004G022082P04LogY * q11EdgeS004G022082P04LogY) = N3.frac (30453992063992504154889) (5633663542199811399645961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P04LogY ^ 2) = (q11EdgeS004G022082P04LogY * q11EdgeS004G022082P04LogY) := pow_two q11EdgeS004G022082P04LogY
  have hBridge10 : (q11EdgeS004G022082P04LogY ^ 2) = N3.frac (30453992063992504154889) (5633663542199811399645961) := hBridge9.trans hBridge8
  have hInt11 : (5633663542199811399645961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5633663542199811399645961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31738164906711326158962808981936201943636143613521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30453992063992504154889 : Int) * (30453992063992504154889 : Int) * (31738164906711326158962808981936201943636143613521 : Int) = (927445632633718423280953321789485928102602321 : Int) * 5633663542199811399645961 * 5633663542199811399645961 := rfl
  have hBridge15 : (q11EdgeS004G022082P04LogP1 * (q11EdgeS004G022082P04LogY ^ 2)) = N3.frac (927445632633718423280953321789485928102602321) (31738164906711326158962808981936201943636143613521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31738164906711326158962808981936201943636143613521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31738164906711326158962808981936201943636143613521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (927445632633718423280953321789485928102602321 : Int) * 31738164906711326158962808981936201943636143613521 = (927445632633718423280953321789485928102602321 : Int) * 31738164906711326158962808981936201943636143613521 := rfl
  have hBridge19 : (q11EdgeS004G022082P04LogP1 * (q11EdgeS004G022082P04LogY ^ 2)) = q11EdgeS004G022082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P04LogY ^ 2) 1 q11EdgeS004G022082P04LogP1 q11EdgeS004G022082P04LogP2 q11EdgeS004G022082P04LogP1_exact hBridge19
theorem q11EdgeS004G022082P04LogP3_exact : (q11EdgeS004G022082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G022082P04LogP3 := by
  have hBridge1 : q11EdgeS004G022082P04LogP3 = N3.frac (28244421936011768292597649543834541570539770733616609354885754897369) (178802142531265076452423984805715927668432694480854343897477693290612638681) := rfl
  have hBridge2 : q11EdgeS004G022082P04LogP2 = N3.frac (927445632633718423280953321789485928102602321) (31738164906711326158962808981936201943636143613521) := rfl
  have hBridge3 : q11EdgeS004G022082P04LogY = N3.frac (174510721917) (2373533977469) := rfl
  have hInt4 : (2373533977469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2373533977469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5633663542199811399645961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (174510721917 : Int) * (174510721917 : Int) * (5633663542199811399645961 : Int) = (30453992063992504154889 : Int) * 2373533977469 * 2373533977469 := rfl
  have hBridge8 : (q11EdgeS004G022082P04LogY * q11EdgeS004G022082P04LogY) = N3.frac (30453992063992504154889) (5633663542199811399645961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P04LogY ^ 2) = (q11EdgeS004G022082P04LogY * q11EdgeS004G022082P04LogY) := pow_two q11EdgeS004G022082P04LogY
  have hBridge10 : (q11EdgeS004G022082P04LogY ^ 2) = N3.frac (30453992063992504154889) (5633663542199811399645961) := hBridge9.trans hBridge8
  have hInt11 : (31738164906711326158962808981936201943636143613521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5633663542199811399645961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (178802142531265076452423984805715927668432694480854343897477693290612638681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (927445632633718423280953321789485928102602321 : Int) * (30453992063992504154889 : Int) * (178802142531265076452423984805715927668432694480854343897477693290612638681 : Int) = (28244421936011768292597649543834541570539770733616609354885754897369 : Int) * 31738164906711326158962808981936201943636143613521 * 5633663542199811399645961 := rfl
  have hBridge15 : (q11EdgeS004G022082P04LogP2 * (q11EdgeS004G022082P04LogY ^ 2)) = N3.frac (28244421936011768292597649543834541570539770733616609354885754897369) (178802142531265076452423984805715927668432694480854343897477693290612638681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (178802142531265076452423984805715927668432694480854343897477693290612638681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (178802142531265076452423984805715927668432694480854343897477693290612638681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28244421936011768292597649543834541570539770733616609354885754897369 : Int) * 178802142531265076452423984805715927668432694480854343897477693290612638681 = (28244421936011768292597649543834541570539770733616609354885754897369 : Int) * 178802142531265076452423984805715927668432694480854343897477693290612638681 := rfl
  have hBridge19 : (q11EdgeS004G022082P04LogP2 * (q11EdgeS004G022082P04LogY ^ 2)) = q11EdgeS004G022082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P04LogY ^ 2) 2 q11EdgeS004G022082P04LogP2 q11EdgeS004G022082P04LogP3 q11EdgeS004G022082P04LogP2_exact hBridge19
theorem q11EdgeS004G022082P04LogP4_exact : (q11EdgeS004G022082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G022082P04LogP4 := by
  have hBridge1 : q11EdgeS004G022082P04LogP4 = N3.frac (860155401491358191581293574184795816209473030589315222510194298326543443229805012274587041) (1007311111645602362706732387683763088309827427530711145401737803378511716687617481239629555414017441) := rfl
  have hBridge2 : q11EdgeS004G022082P04LogP3 = N3.frac (28244421936011768292597649543834541570539770733616609354885754897369) (178802142531265076452423984805715927668432694480854343897477693290612638681) := rfl
  have hBridge3 : q11EdgeS004G022082P04LogY = N3.frac (174510721917) (2373533977469) := rfl
  have hInt4 : (2373533977469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2373533977469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5633663542199811399645961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (174510721917 : Int) * (174510721917 : Int) * (5633663542199811399645961 : Int) = (30453992063992504154889 : Int) * 2373533977469 * 2373533977469 := rfl
  have hBridge8 : (q11EdgeS004G022082P04LogY * q11EdgeS004G022082P04LogY) = N3.frac (30453992063992504154889) (5633663542199811399645961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P04LogY ^ 2) = (q11EdgeS004G022082P04LogY * q11EdgeS004G022082P04LogY) := pow_two q11EdgeS004G022082P04LogY
  have hBridge10 : (q11EdgeS004G022082P04LogY ^ 2) = N3.frac (30453992063992504154889) (5633663542199811399645961) := hBridge9.trans hBridge8
  have hInt11 : (178802142531265076452423984805715927668432694480854343897477693290612638681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5633663542199811399645961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1007311111645602362706732387683763088309827427530711145401737803378511716687617481239629555414017441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28244421936011768292597649543834541570539770733616609354885754897369 : Int) * (30453992063992504154889 : Int) * (1007311111645602362706732387683763088309827427530711145401737803378511716687617481239629555414017441 : Int) = (860155401491358191581293574184795816209473030589315222510194298326543443229805012274587041 : Int) * 178802142531265076452423984805715927668432694480854343897477693290612638681 * 5633663542199811399645961 := rfl
  have hBridge15 : (q11EdgeS004G022082P04LogP3 * (q11EdgeS004G022082P04LogY ^ 2)) = N3.frac (860155401491358191581293574184795816209473030589315222510194298326543443229805012274587041) (1007311111645602362706732387683763088309827427530711145401737803378511716687617481239629555414017441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1007311111645602362706732387683763088309827427530711145401737803378511716687617481239629555414017441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1007311111645602362706732387683763088309827427530711145401737803378511716687617481239629555414017441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (860155401491358191581293574184795816209473030589315222510194298326543443229805012274587041 : Int) * 1007311111645602362706732387683763088309827427530711145401737803378511716687617481239629555414017441 = (860155401491358191581293574184795816209473030589315222510194298326543443229805012274587041 : Int) * 1007311111645602362706732387683763088309827427530711145401737803378511716687617481239629555414017441 := rfl
  have hBridge19 : (q11EdgeS004G022082P04LogP3 * (q11EdgeS004G022082P04LogY ^ 2)) = q11EdgeS004G022082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P04LogY ^ 2) 3 q11EdgeS004G022082P04LogP3 q11EdgeS004G022082P04LogP4 q11EdgeS004G022082P04LogP3_exact hBridge19
theorem q11EdgeS004G022082P04LogP5_exact : (q11EdgeS004G022082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G022082P04LogP5 := by
  have hBridge1 : q11EdgeS004G022082P04LogP5 = N3.frac (26195165770818108539337136879668852615506585417659567996551622048375111583592945275927233095540500865739176193449) (5674851885330593898506815383724468508894507810931752917214018150679465234241962912759001293848215484621891218341404079205801) := rfl
  have hBridge2 : q11EdgeS004G022082P04LogP4 = N3.frac (860155401491358191581293574184795816209473030589315222510194298326543443229805012274587041) (1007311111645602362706732387683763088309827427530711145401737803378511716687617481239629555414017441) := rfl
  have hBridge3 : q11EdgeS004G022082P04LogY = N3.frac (174510721917) (2373533977469) := rfl
  have hInt4 : (2373533977469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2373533977469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5633663542199811399645961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (174510721917 : Int) * (174510721917 : Int) * (5633663542199811399645961 : Int) = (30453992063992504154889 : Int) * 2373533977469 * 2373533977469 := rfl
  have hBridge8 : (q11EdgeS004G022082P04LogY * q11EdgeS004G022082P04LogY) = N3.frac (30453992063992504154889) (5633663542199811399645961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P04LogY ^ 2) = (q11EdgeS004G022082P04LogY * q11EdgeS004G022082P04LogY) := pow_two q11EdgeS004G022082P04LogY
  have hBridge10 : (q11EdgeS004G022082P04LogY ^ 2) = N3.frac (30453992063992504154889) (5633663542199811399645961) := hBridge9.trans hBridge8
  have hInt11 : (1007311111645602362706732387683763088309827427530711145401737803378511716687617481239629555414017441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5633663542199811399645961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5674851885330593898506815383724468508894507810931752917214018150679465234241962912759001293848215484621891218341404079205801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (860155401491358191581293574184795816209473030589315222510194298326543443229805012274587041 : Int) * (30453992063992504154889 : Int) * (5674851885330593898506815383724468508894507810931752917214018150679465234241962912759001293848215484621891218341404079205801 : Int) = (26195165770818108539337136879668852615506585417659567996551622048375111583592945275927233095540500865739176193449 : Int) * 1007311111645602362706732387683763088309827427530711145401737803378511716687617481239629555414017441 * 5633663542199811399645961 := rfl
  have hBridge15 : (q11EdgeS004G022082P04LogP4 * (q11EdgeS004G022082P04LogY ^ 2)) = N3.frac (26195165770818108539337136879668852615506585417659567996551622048375111583592945275927233095540500865739176193449) (5674851885330593898506815383724468508894507810931752917214018150679465234241962912759001293848215484621891218341404079205801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5674851885330593898506815383724468508894507810931752917214018150679465234241962912759001293848215484621891218341404079205801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5674851885330593898506815383724468508894507810931752917214018150679465234241962912759001293848215484621891218341404079205801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26195165770818108539337136879668852615506585417659567996551622048375111583592945275927233095540500865739176193449 : Int) * 5674851885330593898506815383724468508894507810931752917214018150679465234241962912759001293848215484621891218341404079205801 = (26195165770818108539337136879668852615506585417659567996551622048375111583592945275927233095540500865739176193449 : Int) * 5674851885330593898506815383724468508894507810931752917214018150679465234241962912759001293848215484621891218341404079205801 := rfl
  have hBridge19 : (q11EdgeS004G022082P04LogP4 * (q11EdgeS004G022082P04LogY ^ 2)) = q11EdgeS004G022082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P04LogY ^ 2) 4 q11EdgeS004G022082P04LogP4 q11EdgeS004G022082P04LogP5 q11EdgeS004G022082P04LogP4_exact hBridge19
theorem q11EdgeS004G022082P04LogP6_exact : (q11EdgeS004G022082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G022082P04LogP6 := by
  have hBridge1 : q11EdgeS004G022082P04LogP6 = N3.frac (797747370499462765339188776888552102871962992084965684619560209861713748720863595653816292286407917459615036629876632517465167723122161) (31970206173770831561216920608874824970016160233860142411453464470777316013460577595783319577764184060929549476271180063136253290588591627133457419761) := rfl
  have hBridge2 : q11EdgeS004G022082P04LogP5 = N3.frac (26195165770818108539337136879668852615506585417659567996551622048375111583592945275927233095540500865739176193449) (5674851885330593898506815383724468508894507810931752917214018150679465234241962912759001293848215484621891218341404079205801) := rfl
  have hBridge3 : q11EdgeS004G022082P04LogY = N3.frac (174510721917) (2373533977469) := rfl
  have hInt4 : (2373533977469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2373533977469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5633663542199811399645961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (174510721917 : Int) * (174510721917 : Int) * (5633663542199811399645961 : Int) = (30453992063992504154889 : Int) * 2373533977469 * 2373533977469 := rfl
  have hBridge8 : (q11EdgeS004G022082P04LogY * q11EdgeS004G022082P04LogY) = N3.frac (30453992063992504154889) (5633663542199811399645961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P04LogY ^ 2) = (q11EdgeS004G022082P04LogY * q11EdgeS004G022082P04LogY) := pow_two q11EdgeS004G022082P04LogY
  have hBridge10 : (q11EdgeS004G022082P04LogY ^ 2) = N3.frac (30453992063992504154889) (5633663542199811399645961) := hBridge9.trans hBridge8
  have hInt11 : (5674851885330593898506815383724468508894507810931752917214018150679465234241962912759001293848215484621891218341404079205801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5633663542199811399645961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31970206173770831561216920608874824970016160233860142411453464470777316013460577595783319577764184060929549476271180063136253290588591627133457419761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26195165770818108539337136879668852615506585417659567996551622048375111583592945275927233095540500865739176193449 : Int) * (30453992063992504154889 : Int) * (31970206173770831561216920608874824970016160233860142411453464470777316013460577595783319577764184060929549476271180063136253290588591627133457419761 : Int) = (797747370499462765339188776888552102871962992084965684619560209861713748720863595653816292286407917459615036629876632517465167723122161 : Int) * 5674851885330593898506815383724468508894507810931752917214018150679465234241962912759001293848215484621891218341404079205801 * 5633663542199811399645961 := rfl
  have hBridge15 : (q11EdgeS004G022082P04LogP5 * (q11EdgeS004G022082P04LogY ^ 2)) = N3.frac (797747370499462765339188776888552102871962992084965684619560209861713748720863595653816292286407917459615036629876632517465167723122161) (31970206173770831561216920608874824970016160233860142411453464470777316013460577595783319577764184060929549476271180063136253290588591627133457419761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31970206173770831561216920608874824970016160233860142411453464470777316013460577595783319577764184060929549476271180063136253290588591627133457419761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31970206173770831561216920608874824970016160233860142411453464470777316013460577595783319577764184060929549476271180063136253290588591627133457419761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (797747370499462765339188776888552102871962992084965684619560209861713748720863595653816292286407917459615036629876632517465167723122161 : Int) * 31970206173770831561216920608874824970016160233860142411453464470777316013460577595783319577764184060929549476271180063136253290588591627133457419761 = (797747370499462765339188776888552102871962992084965684619560209861713748720863595653816292286407917459615036629876632517465167723122161 : Int) * 31970206173770831561216920608874824970016160233860142411453464470777316013460577595783319577764184060929549476271180063136253290588591627133457419761 := rfl
  have hBridge19 : (q11EdgeS004G022082P04LogP5 * (q11EdgeS004G022082P04LogY ^ 2)) = q11EdgeS004G022082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P04LogY ^ 2) 5 q11EdgeS004G022082P04LogP5 q11EdgeS004G022082P04LogP6 q11EdgeS004G022082P04LogP5_exact hBridge19
def q11EdgeS004G022082P04LogPositive : QI := ⟨((462047867007 : Rat) / 549755813888), ((3609748961 : Rat) / 4294967296)⟩
theorem q11EdgeS004G022082P04LogPositive_exact : logPos q11EdgeS004G022082P04LogArgument q11EdgeS004G022082P04LogK = q11EdgeS004G022082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G022082P04LogArgument q11EdgeS004G022082P04LogK q11EdgeS004G022082P04LogDown q11EdgeS004G022082P04LogUp q11EdgeS004G022082P04LogY q11EdgeS004G022082P04LogH0 q11EdgeS004G022082P04LogP6 q11EdgeS004G022082P04LogPositive
    q11EdgeS004G022082P04LogDown_exact q11EdgeS004G022082P04LogUp_exact q11EdgeS004G022082P04LogY_exact q11EdgeS004G022082P04LogH0_exact q11EdgeS004G022082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082P04LogDown = N3.frac (1274022349693) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G022082P04LogUp = N3.frac (637011174847) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G022082P04LogY = N3.frac (174510721917) (2373533977469) := rfl
  have hBridge7 : q11EdgeS004G022082P04LogH0 = N3.frac (312681090039203762822710598041359071435455813505982762666964575188990556789234501230153841771697497139652006200382367249688756) (312116853693182664417874846104845767989197929601246410446770998287370587883307960201745071161651851654204017008777224356319055) := rfl
  have hBridge8 : q11EdgeS004G022082P04LogP6 = N3.frac (797747370499462765339188776888552102871962992084965684619560209861713748720863595653816292286407917459615036629876632517465167723122161) (31970206173770831561216920608874824970016160233860142411453464470777316013460577595783319577764184060929549476271180063136253290588591627133457419761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1274022349693 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1274022349692 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G022082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2373533977469 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2373533977468 rfl
  have hInt15 : (0 : Int) * 2373533977469 ≤ (174510721917 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 174510721917 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G022082P04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2373533977469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (312116853693182664417874846104845767989197929601246410446770998287370587883307960201745071161651851654204017008777224356319055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (740819957181489791645317542975480837490192920073546245727683280872818498528272760410677134429081967721031607686040333210591749918145371795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (174510721917 : Int) * (312681090039203762822710598041359071435455813505982762666964575188990556789234501230153841771697497139652006200382367249688756 : Int) * (740819957181489791645317542975480837490192920073546245727683280872818498528272760410677134429081967721031607686040333210591749918145371795 : Int) = (54566202752535926482054072146964377780018167484883570711570064263295968775785098423477571496549920524382714168186087070180602603117665252 : Int) * 2373533977469 * 312116853693182664417874846104845767989197929601246410446770998287370587883307960201745071161651851654204017008777224356319055 := rfl
  have hBridge21 : (q11EdgeS004G022082P04LogY * q11EdgeS004G022082P04LogH0) = N3.frac (54566202752535926482054072146964377780018167484883570711570064263295968775785098423477571496549920524382714168186087070180602603117665252) (740819957181489791645317542975480837490192920073546245727683280872818498528272760410677134429081967721031607686040333210591749918145371795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (740819957181489791645317542975480837490192920073546245727683280872818498528272760410677134429081967721031607686040333210591749918145371795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (740819957181489791645317542975480837490192920073546245727683280872818498528272760410677134429081967721031607686040333210591749918145371795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (54566202752535926482054072146964377780018167484883570711570064263295968775785098423477571496549920524382714168186087070180602603117665252 : Int) * (740819957181489791645317542975480837490192920073546245727683280872818498528272760410677134429081967721031607686040333210591749918145371795 : Int) = (109132405505071852964108144293928755560036334969767141423140128526591937551570196846955142993099841048765428336372174140361205206235330504 : Int) * 1 * 740819957181489791645317542975480837490192920073546245727683280872818498528272760410677134429081967721031607686040333210591749918145371795 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G022082P04LogY * q11EdgeS004G022082P04LogH0)) = N3.frac (109132405505071852964108144293928755560036334969767141423140128526591937551570196846955142993099841048765428336372174140361205206235330504) (740819957181489791645317542975480837490192920073546245727683280872818498528272760410677134429081967721031607686040333210591749918145371795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2373533977469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (31970206173770831561216920608874824970016160233860142411453464470777316013460577595783319577764184060929549476271180063136253290588591627133457419761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (75882370620134261617590836534686660571823655465080893029323918666723957995609431483949691840094961444269526209808159850110085815300979348865025772411076249364909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (174510721917 : Int) * (797747370499462765339188776888552102871962992084965684619560209861713748720863595653816292286407917459615036629876632517465167723122161 : Int) * (75882370620134261617590836534686660571823655465080893029323918666723957995609431483949691840094961444269526209808159850110085815300979348865025772411076249364909 : Int) = (139215469533249716040002998825965472525054710767654718625131595722015689028082241397231864782997324202621968735188169871271763530263535489291102637 : Int) * 2373533977469 * 31970206173770831561216920608874824970016160233860142411453464470777316013460577595783319577764184060929549476271180063136253290588591627133457419761 := rfl
  have hBridge31 : (q11EdgeS004G022082P04LogY * q11EdgeS004G022082P04LogP6) = N3.frac (139215469533249716040002998825965472525054710767654718625131595722015689028082241397231864782997324202621968735188169871271763530263535489291102637) (75882370620134261617590836534686660571823655465080893029323918666723957995609431483949691840094961444269526209808159850110085815300979348865025772411076249364909) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2373533977469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2373533977469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5633663542199811399645961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (174510721917 : Int) * (174510721917 : Int) * (5633663542199811399645961 : Int) = (30453992063992504154889 : Int) * 2373533977469 * 2373533977469 := rfl
  have hBridge36 : (q11EdgeS004G022082P04LogY * q11EdgeS004G022082P04LogY) = N3.frac (30453992063992504154889) (5633663542199811399645961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G022082P04LogY ^ 2) = (q11EdgeS004G022082P04LogY * q11EdgeS004G022082P04LogY) := pow_two q11EdgeS004G022082P04LogY
  have hBridge38 : (q11EdgeS004G022082P04LogY ^ 2) = N3.frac (30453992063992504154889) (5633663542199811399645961) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5633663542199811399645961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5633663542199811399645961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5633663542199811399645961 - (30453992063992504154889 : Int) * 1) * (5633663542199811399645961 : Int) = (5603209550135818895491072 : Int) * 1 * 5633663542199811399645961 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G022082P04LogY ^ 2)) = N3.frac (5603209550135818895491072) (5633663542199811399645961) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (75882370620134261617590836534686660571823655465080893029323918666723957995609431483949691840094961444269526209808159850110085815300979348865025772411076249364909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5633663542199811399645961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (75472171982009673311212484828196826546198930854620525963585419022443597499461538259062070907027631906683499100307798509081159871350135232917003616588446373511168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5603209550135818895491072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (139215469533249716040002998825965472525054710767654718625131595722015689028082241397231864782997324202621968735188169871271763530263535489291102637 : Int) * 5633663542199811399645961 * (75472171982009673311212484828196826546198930854620525963585419022443597499461538259062070907027631906683499100307798509081159871350135232917003616588446373511168 : Int) = (139215469533249716040002998825965472525054710767654718625131595722015689028082241397231864782997324202621968735188169871271763530263535489291102637 : Int) * 75882370620134261617590836534686660571823655465080893029323918666723957995609431483949691840094961444269526209808159850110085815300979348865025772411076249364909 * (5603209550135818895491072 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G022082P04LogY * q11EdgeS004G022082P04LogP6) / ((1 : Rat) - (q11EdgeS004G022082P04LogY ^ 2))) = N3.frac (139215469533249716040002998825965472525054710767654718625131595722015689028082241397231864782997324202621968735188169871271763530263535489291102637) (75472171982009673311212484828196826546198930854620525963585419022443597499461538259062070907027631906683499100307798509081159871350135232917003616588446373511168) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (75472171982009673311212484828196826546198930854620525963585419022443597499461538259062070907027631906683499100307798509081159871350135232917003616588446373511168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (37736085991004836655606242414098413273099465427310262981792709511221798749730769129531035453513815953341749550153899254540579935675067616458501808294223186755584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (139215469533249716040002998825965472525054710767654718625131595722015689028082241397231864782997324202621968735188169871271763530263535489291102637 : Int) * (37736085991004836655606242414098413273099465427310262981792709511221798749730769129531035453513815953341749550153899254540579935675067616458501808294223186755584 : Int) = (139215469533249716040002998825965472525054710767654718625131595722015689028082241397231864782997324202621968735188169871271763530263535489291102637 : Int) * 1 * 75472171982009673311212484828196826546198930854620525963585419022443597499461538259062070907027631906683499100307798509081159871350135232917003616588446373511168 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G022082P04LogY * q11EdgeS004G022082P04LogP6) / ((1 : Rat) - (q11EdgeS004G022082P04LogY ^ 2)))) = N3.frac (139215469533249716040002998825965472525054710767654718625131595722015689028082241397231864782997324202621968735188169871271763530263535489291102637) (37736085991004836655606242414098413273099465427310262981792709511221798749730769129531035453513815953341749550153899254540579935675067616458501808294223186755584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G022082P04LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G022082P04LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G022082P04LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G022082P04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((637011174847 : Int) * 1099511627776 - (1274022349693 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G022082P04LogUp - q11EdgeS004G022082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1274022349693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1274022349693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1274022349693 : Int) = (1 : Int) * 1099511627776 * (1274022349693 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G022082P04LogUp - q11EdgeS004G022082P04LogDown) / q11EdgeS004G022082P04LogDown) = N3.frac (1) (1274022349693) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (740819957181489791645317542975480837490192920073546245727683280872818498528272760410677134429081967721031607686040333210591749918145371795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (37736085991004836655606242414098413273099465427310262981792709511221798749730769129531035453513815953341749550153899254540579935675067616458501808294223186755584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2075484729505266016058343332775412730020470598502064463998599023117198931235192302124206949943259877433796225258464458999731896462128718905217599456182275271557120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((109132405505071852964108144293928755560036334969767141423140128526591937551570196846955142993099841048765428336372174140361205206235330504 : Int) * 37736085991004836655606242414098413273099465427310262981792709511221798749730769129531035453513815953341749550153899254540579935675067616458501808294223186755584 - (139215469533249716040002998825965472525054710767654718625131595722015689028082241397231864782997324202621968735188169871271763530263535489291102637 : Int) * 740819957181489791645317542975480837490192920073546245727683280872818498528272760410677134429081967721031607686040333210591749918145371795) * (2075484729505266016058343332775412730020470598502064463998599023117198931235192302124206949943259877433796225258464458999731896462128718905217599456182275271557120 : Int) = (305745868377649054520510274236564748820516403835608937552988355885525859163008143506209841101004764652358051537182688407660584093446036812432685836572823639985109 : Int) * 740819957181489791645317542975480837490192920073546245727683280872818498528272760410677134429081967721031607686040333210591749918145371795 * 37736085991004836655606242414098413273099465427310262981792709511221798749730769129531035453513815953341749550153899254540579935675067616458501808294223186755584 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G022082P04LogY * q11EdgeS004G022082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G022082P04LogY * q11EdgeS004G022082P04LogP6) / ((1 : Rat) - (q11EdgeS004G022082P04LogY ^ 2))))) = N3.frac (305745868377649054520510274236564748820516403835608937552988355885525859163008143506209841101004764652358051537182688407660584093446036812432685836572823639985109) (2075484729505266016058343332775412730020470598502064463998599023117198931235192302124206949943259877433796225258464458999731896462128718905217599456182275271557120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G022082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2075484729505266016058343332775412730020470598502064463998599023117198931235192302124206949943259877433796225258464458999731896462128718905217599456182275271557120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (197933648062254525762399991300145409585997638559538313293323423682899373172301511967106528276754367583636877561422773265813054701054450884362945504778125312000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((305745868377649054520510274236564748820516403835608937552988355885525859163008143506209841101004764652358051537182688407660584093446036812432685836572823639985109 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 2075484729505266016058343332775412730020470598502064463998599023117198931235192302124206949943259877433796225258464458999731896462128718905217599456182275271557120) * (197933648062254525762399991300145409585997638559538313293323423682899373172301511967106528276754367583636877561422773265813054701054450884362945504778125312000000000000000000000 : Int) = (166355348294205181861331024123604545990529481882230781457330556461042680254132222736944518833447658124395372813514768846400058858406536312401564151368998292317830657711479116229 : Int) * 2075484729505266016058343332775412730020470598502064463998599023117198931235192302124206949943259877433796225258464458999731896462128718905217599456182275271557120 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G022082P04LogY * q11EdgeS004G022082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G022082P04LogY * q11EdgeS004G022082P04LogP6) / ((1 : Rat) - (q11EdgeS004G022082P04LogY ^ 2))))) + ((q11EdgeS004G022082P04LogK : Rat) * L2.lo)) = N3.frac (166355348294205181861331024123604545990529481882230781457330556461042680254132222736944518833447658124395372813514768846400058858406536312401564151368998292317830657711479116229) (197933648062254525762399991300145409585997638559538313293323423682899373172301511967106528276754367583636877561422773265813054701054450884362945504778125312000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (740819957181489791645317542975480837490192920073546245727683280872818498528272760410677134429081967721031607686040333210591749918145371795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (37736085991004836655606242414098413273099465427310262981792709511221798749730769129531035453513815953341749550153899254540579935675067616458501808294223186755584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2075484729505266016058343332775412730020470598502064463998599023117198931235192302124206949943259877433796225258464458999731896462128718905217599456182275271557120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((109132405505071852964108144293928755560036334969767141423140128526591937551570196846955142993099841048765428336372174140361205206235330504 : Int) * 37736085991004836655606242414098413273099465427310262981792709511221798749730769129531035453513815953341749550153899254540579935675067616458501808294223186755584 + (139215469533249716040002998825965472525054710767654718625131595722015689028082241397231864782997324202621968735188169871271763530263535489291102637 : Int) * 740819957181489791645317542975480837490192920073546245727683280872818498528272760410677134429081967721031607686040333210591749918145371795) * (2075484729505266016058343332775412730020470598502064463998599023117198931235192302124206949943259877433796225258464458999731896462128718905217599456182275271557120 : Int) = (305745868377664368222158931705329149150387260037586693571172797904574623638537565232002930147558460157484181242844976824221454792131876706421014825476645661275179 : Int) * 740819957181489791645317542975480837490192920073546245727683280872818498528272760410677134429081967721031607686040333210591749918145371795 * 37736085991004836655606242414098413273099465427310262981792709511221798749730769129531035453513815953341749550153899254540579935675067616458501808294223186755584 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G022082P04LogY * q11EdgeS004G022082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G022082P04LogY * q11EdgeS004G022082P04LogP6) / ((1 : Rat) - (q11EdgeS004G022082P04LogY ^ 2))))) = N3.frac (305745868377664368222158931705329149150387260037586693571172797904574623638537565232002930147558460157484181242844976824221454792131876706421014825476645661275179) (2075484729505266016058343332775412730020470598502064463998599023117198931235192302124206949943259877433796225258464458999731896462128718905217599456182275271557120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (2075484729505266016058343332775412730020470598502064463998599023117198931235192302124206949943259877433796225258464458999731896462128718905217599456182275271557120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1274022349693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2075484729505266016058343332775412730020470598502064463998599023117198931235192302124206949943259877433796225258464458999731896462128718905217599456182275271557120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((305745868377664368222158931705329149150387260037586693571172797904574623638537565232002930147558460157484181242844976824221454792131876706421014825476645661275179 : Int) * 1274022349693 + (1 : Int) * 2075484729505266016058343332775412730020470598502064463998599023117198931235192302124206949943259877433796225258464458999731896462128718905217599456182275271557120) * (2075484729505266016058343332775412730020470598502064463998599023117198931235192302124206949943259877433796225258464458999731896462128718905217599456182275271557120 : Int) = (305745868379293448536178064629066489504238019577756969059145468901128341098093270978702581033872189090137187416369537928295103671172611040734407490479287999231019 : Int) * 2075484729505266016058343332775412730020470598502064463998599023117198931235192302124206949943259877433796225258464458999731896462128718905217599456182275271557120 * 1274022349693 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G022082P04LogY * q11EdgeS004G022082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G022082P04LogY * q11EdgeS004G022082P04LogP6) / ((1 : Rat) - (q11EdgeS004G022082P04LogY ^ 2))))) + ((q11EdgeS004G022082P04LogUp - q11EdgeS004G022082P04LogDown) / q11EdgeS004G022082P04LogDown)) = N3.frac (305745868379293448536178064629066489504238019577756969059145468901128341098093270978702581033872189090137187416369537928295103671172611040734407490479287999231019) (2075484729505266016058343332775412730020470598502064463998599023117198931235192302124206949943259877433796225258464458999731896462128718905217599456182275271557120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G022082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2075484729505266016058343332775412730020470598502064463998599023117198931235192302124206949943259877433796225258464458999731896462128718905217599456182275271557120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (197933648062254525762399991300145409585997638559538313293323423682899373172301511967106528276754367583636877561422773265813054701054450884362945504778125312000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((305745868379293448536178064629066489504238019577756969059145468901128341098093270978702581033872189090137187416369537928295103671172611040734407490479287999231019 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 2075484729505266016058343332775412730020470598502064463998599023117198931235192302124206949943259877433796225258464458999731896462128718905217599456182275271557120) * (197933648062254525762399991300145409585997638559538313293323423682899373172301511967106528276754367583636877561422773265813054701054450884362945504778125312000000000000000000000 : Int) = (166355348294362003495408408607133351408523023511537903138179401333908790712418863523650483767234299888073288656441758344354266832171436394732406508085973797970365867315378335291 : Int) * 2075484729505266016058343332775412730020470598502064463998599023117198931235192302124206949943259877433796225258464458999731896462128718905217599456182275271557120 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G022082P04LogY * q11EdgeS004G022082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G022082P04LogY * q11EdgeS004G022082P04LogP6) / ((1 : Rat) - (q11EdgeS004G022082P04LogY ^ 2))))) + ((q11EdgeS004G022082P04LogUp - q11EdgeS004G022082P04LogDown) / q11EdgeS004G022082P04LogDown)) + ((q11EdgeS004G022082P04LogK : Rat) * L2.hi)) = N3.frac (166355348294362003495408408607133351408523023511537903138179401333908790712418863523650483767234299888073288656441758344354266832171436394732406508085973797970365867315378335291) (197933648062254525762399991300145409585997638559538313293323423682899373172301511967106528276754367583636877561422773265813054701054450884362945504778125312000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (197933648062254525762399991300145409585997638559538313293323423682899373172301511967106528276754367583636877561422773265813054701054450884362945504778125312000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (924095734014 : Int) * 197933648062254525762399991300145409585997638559538313293323423682899373172301511967106528276754367583636877561422773265813054701054450884362945504778125312000000000000000000000 ≤ (166355348294205181861331024123604545990529481882230781457330556461042680254132222736944518833447658124395372813514768846400058858406536312401564151368998292317830657711479116229 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47119704387690921338471730255365243302239586492834728436503865072348176865553483526549372667819552227976354874691716634332912639608694819191916805429500041465090045577688776704 rfl
  have hInt114 : (166355348294205181861331024123604545990529481882230781457330556461042680254132222736944518833447658124395372813514768846400058858406536312401564151368998292317830657711479116229 : Int) * 1099511627776 < ((924095734014 : Int)+1) * 197933648062254525762399991300145409585997638559538313293323423682899373172301511967106528276754367583636877561422773265813054701054450884362945504778125312000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 150813943674563604423928261044780166283758052066703584856819558610551196306748028440557155608934815355660522686731056631480142061445756065171028699348625270534909954422311223295 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G022082P04LogY * q11EdgeS004G022082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G022082P04LogY * q11EdgeS004G022082P04LogP6) / ((1 : Rat) - (q11EdgeS004G022082P04LogY ^ 2))))) + ((q11EdgeS004G022082P04LogK : Rat) * L2.lo))) = N3.frac (924095734014) 1099511627776 := root129_rdn_cert (924095734014 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (197933648062254525762399991300145409585997638559538313293323423682899373172301511967106528276754367583636877561422773265813054701054450884362945504778125312000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((924095734016 : Int)-1) * 197933648062254525762399991300145409585997638559538313293323423682899373172301511967106528276754367583636877561422773265813054701054450884362945504778125312000000000000000000000 < (166355348294362003495408408607133351408523023511537903138179401333908790712418863523650483767234299888073288656441758344354266832171436394732406508085973797970365867315378335291 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21613266480353641009433644678066870410934494272711006717509325886010563079320696995969389457153945684132836532157174511603850596135139737958756852191052102201668593092516642815 rfl
  have hInt118 : (166355348294362003495408408607133351408523023511537903138179401333908790712418863523650483767234299888073288656441758344354266832171436394732406508085973797970365867315378335291 : Int) * 1099511627776 ≤ (924095734016 : Int) * 197933648062254525762399991300145409585997638559538313293323423682899373172301511967106528276754367583636877561422773265813054701054450884362945504778125312000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 176320381581900884752966346622078539175063144286827306575814097796888810092980814971137138819600421899504041029265598754209204104919311146404188652587073209798331406907483357184 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G022082P04LogY * q11EdgeS004G022082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G022082P04LogY * q11EdgeS004G022082P04LogP6) / ((1 : Rat) - (q11EdgeS004G022082P04LogY ^ 2))))) + ((q11EdgeS004G022082P04LogUp - q11EdgeS004G022082P04LogDown) / q11EdgeS004G022082P04LogDown)) + ((q11EdgeS004G022082P04LogK : Rat) * L2.hi))) = N3.frac (924095734016) 1099511627776 := root129_rup_cert (924095734016 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G022082P04LogPositive.lo = N3.frac (462047867007) (549755813888) := rfl
  have hBridge121 : q11EdgeS004G022082P04LogPositive.hi = N3.frac (3609748961) (4294967296) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (924095734014 : Int) * 549755813888 = (462047867007 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G022082P04LogY * q11EdgeS004G022082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G022082P04LogY * q11EdgeS004G022082P04LogP6) / ((1 : Rat) - (q11EdgeS004G022082P04LogY ^ 2))))) + ((q11EdgeS004G022082P04LogK : Rat) * L2.lo))) = q11EdgeS004G022082P04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (924095734016 : Int) * 4294967296 = (3609748961 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G022082P04LogY * q11EdgeS004G022082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G022082P04LogY * q11EdgeS004G022082P04LogP6) / ((1 : Rat) - (q11EdgeS004G022082P04LogY ^ 2))))) + ((q11EdgeS004G022082P04LogUp - q11EdgeS004G022082P04LogDown) / q11EdgeS004G022082P04LogDown)) + ((q11EdgeS004G022082P04LogK : Rat) * L2.hi))) = q11EdgeS004G022082P04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G022082P04LogValue : QI := ⟨((462047867007 : Rat) / 549755813888), ((3609748961 : Rat) / 4294967296)⟩
theorem q11EdgeS004G022082P04LogValue_exact : logI q11EdgeS004G022082P04LogArgument = q11EdgeS004G022082P04LogValue := by
  refine q11LogI082_exact q11EdgeS004G022082P04LogArgument q11EdgeS004G022082P04LogK q11EdgeS004G022082P04LogPositive q11EdgeS004G022082P04LogValue q11EdgeS004G022082P04LogK_exact q11EdgeS004G022082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082P04LogArgument = N3.frac (78333774841582471892321250924988470484326361) (33801956577382884354898591649445684025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (33801956577382884354898591649445684025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33801956577382884354898591649445684024999999 rfl
  have hInt7 : (0 : Int) * 33801956577382884354898591649445684025000000 < (78333774841582471892321250924988470484326361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78333774841582471892321250924988470484326360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G022082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G022082P04LogPositive.lo = N3.frac (462047867007) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G022082P04LogPositive.hi = N3.frac (3609748961) (4294967296) := rfl
  have hBridge11 : q11EdgeS004G022082P04LogValue.lo = N3.frac (462047867007) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G022082P04LogValue.hi = N3.frac (3609748961) (4294967296) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (462047867007 : Int) * 549755813888 = (462047867007 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G022082P04LogPositive.lo = q11EdgeS004G022082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3609748961 : Int) * 4294967296 = (3609748961 : Int) * 4294967296 := rfl
  have hBridge20 : q11EdgeS004G022082P04LogPositive.hi = q11EdgeS004G022082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G022082P04AtanMagnitude : Rat := ((7549286702146719877019 : Rat) / 4619745136950000000000)
def q11EdgeS004G022082P04AtanReduced : Rat := ((4619745136950000000000 : Rat) / 7549286702146719877019)
def q11EdgeS004G022082P04AtanRatio : Rat := ((1690203571753280122981 : Rat) / 19718318541243439754038)
def q11EdgeS004G022082P04AtanDown : Rat := ((47123655005 : Rat) / 549755813888)
def q11EdgeS004G022082P04AtanUp : Rat := ((94247310011 : Rat) / 1099511627776)
def q11EdgeS004G022082P04AtanIndex : Nat := 2
theorem q11EdgeS004G022082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G022082P04AtanArgument = q11EdgeS004G022082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G022082P04AtanArgument = N3.frac (7549286702146719877019) (4619745136950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4619745136950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4619745136949999999999 rfl
  have hInt5 : (0 : Int) * 4619745136950000000000 ≤ (7549286702146719877019 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7549286702146719877019 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G022082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G022082P04AtanMagnitude = N3.frac (7549286702146719877019) (4619745136950000000000) := rfl
  have hInt8 : (4619745136950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4619745136950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7549286702146719877019 : Int) * 4619745136950000000000 = (7549286702146719877019 : Int) * 4619745136950000000000 := rfl
  have hBridge11 : q11EdgeS004G022082P04AtanArgument = q11EdgeS004G022082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G022082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G022082P04AtanMagnitude = q11EdgeS004G022082P04AtanReduced := by
  have hBridge1 : q11EdgeS004G022082P04AtanMagnitude = N3.frac (7549286702146719877019) (4619745136950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4619745136950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4619745136949999999999 rfl
  have hInt5 : (1 : Int) * 4619745136950000000000 < (7549286702146719877019 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2929541565196719877018 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G022082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4619745136950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7549286702146719877019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7549286702146719877019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4619745136950000000000 * (7549286702146719877019 : Int) = (4619745136950000000000 : Int) * 1 * (7549286702146719877019 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G022082P04AtanMagnitude) = N3.frac (4619745136950000000000) (7549286702146719877019) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G022082P04AtanReduced = N3.frac (4619745136950000000000) (7549286702146719877019) := rfl
  have hInt14 : (7549286702146719877019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7549286702146719877019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4619745136950000000000 : Int) * 7549286702146719877019 = (4619745136950000000000 : Int) * 7549286702146719877019 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G022082P04AtanMagnitude) = q11EdgeS004G022082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G022082P04AtanIndex_exact : atIdx q11EdgeS004G022082P04AtanReduced = q11EdgeS004G022082P04AtanIndex := by
  have hBridge1 : q11EdgeS004G022082P04AtanReduced = N3.frac (4619745136950000000000) (7549286702146719877019) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (7549286702146719877019 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7549286702146719877018 rfl
  have hInt12 : (1 : Int) * 7549286702146719877019 ≤ (4619745136950000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29408674393453280122981 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G022082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (7549286702146719877019 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7549286702146719877018 rfl
  have hInt24 : (3 : Int) * 7549286702146719877019 ≤ (4619745136950000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14310100989159840368943 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G022082P04AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (7549286702146719877019 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7549286702146719877018 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (4619745136950000000000 : Int) * 8 < (5 : Int) * 7549286702146719877019 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 788472415133599385094 rfl
  have hBridge37 : q11EdgeS004G022082P04AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G022082P04AtanIndex]
theorem q11EdgeS004G022082P04AtanRatio_exact : (q11EdgeS004G022082P04AtanReduced - (q11EdgeS004G022082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G022082P04AtanReduced * ((q11EdgeS004G022082P04AtanIndex : Rat) / 4)) = q11EdgeS004G022082P04AtanRatio := by
  have hBridge1 : q11EdgeS004G022082P04AtanReduced = N3.frac (4619745136950000000000) (7549286702146719877019) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G022082P04AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G022082P04AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G022082P04AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G022082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7549286702146719877019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15098573404293439754038 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4619745136950000000000 : Int) * 2 - (1 : Int) * 7549286702146719877019) * (15098573404293439754038 : Int) = (1690203571753280122981 : Int) * 7549286702146719877019 * 2 := rfl
  have hBridge16 : (q11EdgeS004G022082P04AtanReduced - ((q11EdgeS004G022082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (1690203571753280122981) (15098573404293439754038) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7549286702146719877019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7549286702146719877019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4619745136950000000000 : Int) * (1 : Int) * (7549286702146719877019 : Int) = (2309872568475000000000 : Int) * 7549286702146719877019 * 2 := rfl
  have hBridge22 : (q11EdgeS004G022082P04AtanReduced * ((q11EdgeS004G022082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (2309872568475000000000) (7549286702146719877019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7549286702146719877019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7549286702146719877019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 7549286702146719877019 + (2309872568475000000000 : Int) * 1) * (7549286702146719877019 : Int) = (9859159270621719877019 : Int) * 1 * 7549286702146719877019 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G022082P04AtanReduced * ((q11EdgeS004G022082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (9859159270621719877019) (7549286702146719877019) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (15098573404293439754038 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7549286702146719877019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19718318541243439754038 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9859159270621719877019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1690203571753280122981 : Int) * 7549286702146719877019 * (19718318541243439754038 : Int) = (1690203571753280122981 : Int) * 15098573404293439754038 * (9859159270621719877019 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G022082P04AtanReduced - ((q11EdgeS004G022082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G022082P04AtanReduced * ((q11EdgeS004G022082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1690203571753280122981) (19718318541243439754038) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G022082P04AtanRatio = N3.frac (1690203571753280122981) (19718318541243439754038) := rfl
  have hInt35 : (19718318541243439754038 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (19718318541243439754038 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1690203571753280122981 : Int) * 19718318541243439754038 = (1690203571753280122981 : Int) * 19718318541243439754038 := rfl
  have hBridge38 : ((q11EdgeS004G022082P04AtanReduced - ((q11EdgeS004G022082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G022082P04AtanReduced * ((q11EdgeS004G022082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G022082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G022082P04AtanDown_exact : rdn q11EdgeS004G022082P04AtanRatio = q11EdgeS004G022082P04AtanDown := by
  have hBridge1 : q11EdgeS004G022082P04AtanRatio = N3.frac (1690203571753280122981) (19718318541243439754038) := rfl
  have hInt2 : 0 < (19718318541243439754038 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (94247310010 : Int) * 19718318541243439754038 ≤ (1690203571753280122981 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18756804908567240199876 rfl
  have hInt4 : (1690203571753280122981 : Int) * 1099511627776 < ((94247310010 : Int)+1) * 19718318541243439754038 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 961513632676199554161 rfl
  have hBridge5 : (rdn q11EdgeS004G022082P04AtanRatio) = N3.frac (94247310010) 1099511627776 := root129_rdn_cert (94247310010 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G022082P04AtanDown = N3.frac (47123655005) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (94247310010 : Int) * 549755813888 = (47123655005 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G022082P04AtanRatio) = q11EdgeS004G022082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G022082P04AtanUp_exact : rup q11EdgeS004G022082P04AtanRatio = q11EdgeS004G022082P04AtanUp := by
  have hBridge1 : q11EdgeS004G022082P04AtanRatio = N3.frac (1690203571753280122981) (19718318541243439754038) := rfl
  have hInt2 : 0 < (19718318541243439754038 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((94247310011 : Int)-1) * 19718318541243439754038 < (1690203571753280122981 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18756804908567240199875 rfl
  have hInt4 : (1690203571753280122981 : Int) * 1099511627776 ≤ (94247310011 : Int) * 19718318541243439754038 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 961513632676199554162 rfl
  have hBridge5 : (rup q11EdgeS004G022082P04AtanRatio) = N3.frac (94247310011) 1099511627776 := root129_rup_cert (94247310011 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G022082P04AtanUp = N3.frac (94247310011) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (94247310011 : Int) * 1099511627776 = (94247310011 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G022082P04AtanRatio) = q11EdgeS004G022082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G022082P04AtanH0 : Rat := ((249042357378213365782603886283549156719981559820006761235362284073274161843281854828783414754656470882925090385044118351 : Rat) / (99 * 2 ^ 390))
def q11EdgeS004G022082P04AtanH1 : Rat := ((274134571282619181973174017228222579174834195716966282759893266643033180608781930491780546188713 : Rat) / (99 * 2 ^ 312))
def q11EdgeS004G022082P04AtanH2 : Rat := ((2718829224668283732788605234298187120127917618682248291540637118142024091 : Rat) / (495 * 2 ^ 234))
def q11EdgeS004G022082P04AtanH3 : Rat := ((8991673736551454444349738649046700829165731401839 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G022082P04AtanH4 : Rat := ((3304560254190957876491759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G022082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G022082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G022082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G022082P04AtanP1 : Rat := ((2220638861030261550025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G022082P04AtanP2 : Rat := ((4931236951117777268960136804459915577500625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G022082P04AtanP3 : Rat := ((10950496406600520465076707944351491707816152505143936927906265625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G022082P04AtanP4 : Rat := ((24317097868069351642382055397419302992616113278924579923179051129432733400721875390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G022082P04AtanP5 : Rat := ((53999492513310926373745168359459363816508262695369739183123038552671662187881043356899863481370214853515625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G022082P04AtanP6 : Rat := ((119913371550970911225464502546841261500187348189022587305859187452625168894764605226256192474619467779293374758037786133056640625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G022082P04AtanH6_exact : hsum (-q11EdgeS004G022082P04AtanDown ^ 2) 6 0 = q11EdgeS004G022082P04AtanH6 := by
  have hBridge1 : q11EdgeS004G022082P04AtanDown = N3.frac (47123655005) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47123655005 : Int) * (47123655005 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2220638861030261550025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G022082P04AtanDown * q11EdgeS004G022082P04AtanDown) = N3.frac (2220638861030261550025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P04AtanDown ^ 2) = (q11EdgeS004G022082P04AtanDown * q11EdgeS004G022082P04AtanDown) := pow_two q11EdgeS004G022082P04AtanDown
  have hBridge8 : (q11EdgeS004G022082P04AtanDown ^ 2) = N3.frac (2220638861030261550025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082P04AtanDown ^ 2)) = N3.frac (-2220638861030261550025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2220638861030261550025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G022082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G022082P04AtanH5_exact : hsum (-q11EdgeS004G022082P04AtanDown ^ 2) 5 1 = q11EdgeS004G022082P04AtanH5 := by
  have hBridge1 : q11EdgeS004G022082P04AtanDown = N3.frac (47123655005) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47123655005 : Int) * (47123655005 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2220638861030261550025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G022082P04AtanDown * q11EdgeS004G022082P04AtanDown) = N3.frac (2220638861030261550025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P04AtanDown ^ 2) = (q11EdgeS004G022082P04AtanDown * q11EdgeS004G022082P04AtanDown) := pow_two q11EdgeS004G022082P04AtanDown
  have hBridge8 : (q11EdgeS004G022082P04AtanDown ^ 2) = N3.frac (2220638861030261550025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082P04AtanDown ^ 2)) = N3.frac (-2220638861030261550025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2220638861030261550025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2220638861030261550025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G022082P04AtanDown ^ 2)) * q11EdgeS004G022082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G022082P04AtanDown ^ 2)) * q11EdgeS004G022082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G022082P04AtanDown ^ 2)) * q11EdgeS004G022082P04AtanH6)) = q11EdgeS004G022082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082P04AtanDown ^ 2) 5 0 q11EdgeS004G022082P04AtanH6 q11EdgeS004G022082P04AtanH5 q11EdgeS004G022082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d56c0ad791e46e8a : q11EdgeS004G022082P04AtanH4 = N3.frac (3304560254190957876491759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G022082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P04AtanH4_exact : hsum (-q11EdgeS004G022082P04AtanDown ^ 2) 4 2 = q11EdgeS004G022082P04AtanH4 := by
  have hBridge1 : q11EdgeS004G022082P04AtanDown = N3.frac (47123655005) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47123655005 : Int) * (47123655005 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2220638861030261550025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G022082P04AtanDown * q11EdgeS004G022082P04AtanDown) = N3.frac (2220638861030261550025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P04AtanDown ^ 2) = (q11EdgeS004G022082P04AtanDown * q11EdgeS004G022082P04AtanDown) := pow_two q11EdgeS004G022082P04AtanDown
  have hBridge8 : (q11EdgeS004G022082P04AtanDown ^ 2) = N3.frac (2220638861030261550025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082P04AtanDown ^ 2)) = N3.frac (-2220638861030261550025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2220638861030261550025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082P04AtanH4 = N3.frac (3304560254190957876491759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d56c0ad791e46e8a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2220638861030261550025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2220638861030261550025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G022082P04AtanDown ^ 2)) * q11EdgeS004G022082P04AtanH5) = N3.frac (-2220638861030261550025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2220638861030261550025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3304560254190957876491759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G022082P04AtanDown ^ 2)) * q11EdgeS004G022082P04AtanH5)) = N3.frac (3304560254190957876491759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3304560254190957876491759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3304560254190957876491759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G022082P04AtanDown ^ 2)) * q11EdgeS004G022082P04AtanH5)) = q11EdgeS004G022082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082P04AtanDown ^ 2) 4 1 q11EdgeS004G022082P04AtanH5 q11EdgeS004G022082P04AtanH4 q11EdgeS004G022082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9de53797c22e53b4 : q11EdgeS004G022082P04AtanH3 = N3.frac (8991673736551454444349738649046700829165731401839) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G022082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P04AtanH3_exact : hsum (-q11EdgeS004G022082P04AtanDown ^ 2) 3 3 = q11EdgeS004G022082P04AtanH3 := by
  have hBridge1 : q11EdgeS004G022082P04AtanDown = N3.frac (47123655005) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47123655005 : Int) * (47123655005 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2220638861030261550025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G022082P04AtanDown * q11EdgeS004G022082P04AtanDown) = N3.frac (2220638861030261550025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P04AtanDown ^ 2) = (q11EdgeS004G022082P04AtanDown * q11EdgeS004G022082P04AtanDown) := pow_two q11EdgeS004G022082P04AtanDown
  have hBridge8 : (q11EdgeS004G022082P04AtanDown ^ 2) = N3.frac (2220638861030261550025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082P04AtanDown ^ 2)) = N3.frac (-2220638861030261550025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2220638861030261550025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082P04AtanH3 = N3.frac (8991673736551454444349738649046700829165731401839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9de53797c22e53b4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082P04AtanH4 = N3.frac (3304560254190957876491759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d56c0ad791e46e8a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2220638861030261550025 : Int) * (3304560254190957876491759 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-7338234919072480290794464769328622136478743975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G022082P04AtanDown ^ 2)) * q11EdgeS004G022082P04AtanH4) = N3.frac (-7338234919072480290794464769328622136478743975) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-7338234919072480290794464769328622136478743975 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8991673736551454444349738649046700829165731401839 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G022082P04AtanDown ^ 2)) * q11EdgeS004G022082P04AtanH4)) = N3.frac (8991673736551454444349738649046700829165731401839) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8991673736551454444349738649046700829165731401839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8991673736551454444349738649046700829165731401839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G022082P04AtanDown ^ 2)) * q11EdgeS004G022082P04AtanH4)) = q11EdgeS004G022082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082P04AtanDown ^ 2) 3 2 q11EdgeS004G022082P04AtanH4 q11EdgeS004G022082P04AtanH3 q11EdgeS004G022082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_aabce06ddd8a4343 : q11EdgeS004G022082P04AtanH2 = N3.frac (2718829224668283732788605234298187120127917618682248291540637118142024091) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G022082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P04AtanH2_exact : hsum (-q11EdgeS004G022082P04AtanDown ^ 2) 2 4 = q11EdgeS004G022082P04AtanH2 := by
  have hBridge1 : q11EdgeS004G022082P04AtanDown = N3.frac (47123655005) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47123655005 : Int) * (47123655005 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2220638861030261550025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G022082P04AtanDown * q11EdgeS004G022082P04AtanDown) = N3.frac (2220638861030261550025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P04AtanDown ^ 2) = (q11EdgeS004G022082P04AtanDown * q11EdgeS004G022082P04AtanDown) := pow_two q11EdgeS004G022082P04AtanDown
  have hBridge8 : (q11EdgeS004G022082P04AtanDown ^ 2) = N3.frac (2220638861030261550025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082P04AtanDown ^ 2)) = N3.frac (-2220638861030261550025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2220638861030261550025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082P04AtanH2 = N3.frac (2718829224668283732788605234298187120127917618682248291540637118142024091) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_aabce06ddd8a4343
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082P04AtanH3 = N3.frac (8991673736551454444349738649046700829165731401839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9de53797c22e53b4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2220638861030261550025 : Int) * (8991673736551454444349738649046700829165731401839 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-2852465732155905407111617432702991808544306859444956860744494896499425 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G022082P04AtanDown ^ 2)) * q11EdgeS004G022082P04AtanH3) = N3.frac (-2852465732155905407111617432702991808544306859444956860744494896499425) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-2852465732155905407111617432702991808544306859444956860744494896499425 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2718829224668283732788605234298187120127917618682248291540637118142024091 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G022082P04AtanDown ^ 2)) * q11EdgeS004G022082P04AtanH3)) = N3.frac (2718829224668283732788605234298187120127917618682248291540637118142024091) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2718829224668283732788605234298187120127917618682248291540637118142024091 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2718829224668283732788605234298187120127917618682248291540637118142024091 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G022082P04AtanDown ^ 2)) * q11EdgeS004G022082P04AtanH3)) = q11EdgeS004G022082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082P04AtanDown ^ 2) 2 3 q11EdgeS004G022082P04AtanH3 q11EdgeS004G022082P04AtanH2 q11EdgeS004G022082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3507e3a2f8adb701 : q11EdgeS004G022082P04AtanH1 = N3.frac (274134571282619181973174017228222579174834195716966282759893266643033180608781930491780546188713) (((99 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G022082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P04AtanH1_exact : hsum (-q11EdgeS004G022082P04AtanDown ^ 2) 1 5 = q11EdgeS004G022082P04AtanH1 := by
  have hBridge1 : q11EdgeS004G022082P04AtanDown = N3.frac (47123655005) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47123655005 : Int) * (47123655005 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2220638861030261550025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G022082P04AtanDown * q11EdgeS004G022082P04AtanDown) = N3.frac (2220638861030261550025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P04AtanDown ^ 2) = (q11EdgeS004G022082P04AtanDown * q11EdgeS004G022082P04AtanDown) := pow_two q11EdgeS004G022082P04AtanDown
  have hBridge8 : (q11EdgeS004G022082P04AtanDown ^ 2) = N3.frac (2220638861030261550025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082P04AtanDown ^ 2)) = N3.frac (-2220638861030261550025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2220638861030261550025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082P04AtanH1 = N3.frac (274134571282619181973174017228222579174834195716966282759893266643033180608781930491780546188713) (((99 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3507e3a2f8adb701
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082P04AtanH2 = N3.frac (2718829224668283732788605234298187120127917618682248291540637118142024091) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_aabce06ddd8a4343
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2220638861030261550025 : Int) * (2718829224668283732788605234298187120127917618682248291540637118142024091 : Int) * (((99 * 2 ^ 312 : Nat) : Int) : Int) = (-1207507566560633335559249582696248098170684118070988366092565615299830917628765409616910330455 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G022082P04AtanDown ^ 2)) * q11EdgeS004G022082P04AtanH2) = N3.frac (-1207507566560633335559249582696248098170684118070988366092565615299830917628765409616910330455) (((99 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 312 : Nat) : Int) + (-1207507566560633335559249582696248098170684118070988366092565615299830917628765409616910330455 : Int) * 3) * (((99 * 2 ^ 312 : Nat) : Int) : Int) = (274134571282619181973174017228222579174834195716966282759893266643033180608781930491780546188713 : Int) * 3 * ((99 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G022082P04AtanDown ^ 2)) * q11EdgeS004G022082P04AtanH2)) = N3.frac (274134571282619181973174017228222579174834195716966282759893266643033180608781930491780546188713) (((99 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (274134571282619181973174017228222579174834195716966282759893266643033180608781930491780546188713 : Int) * ((99 * 2 ^ 312 : Nat) : Int) = (274134571282619181973174017228222579174834195716966282759893266643033180608781930491780546188713 : Int) * ((99 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G022082P04AtanDown ^ 2)) * q11EdgeS004G022082P04AtanH2)) = q11EdgeS004G022082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082P04AtanDown ^ 2) 1 4 q11EdgeS004G022082P04AtanH2 q11EdgeS004G022082P04AtanH1 q11EdgeS004G022082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_de14a6269802114d : q11EdgeS004G022082P04AtanH0 = N3.frac (249042357378213365782603886283549156719981559820006761235362284073274161843281854828783414754656470882925090385044118351) (((99 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G022082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P04AtanH0_exact : hsum (-q11EdgeS004G022082P04AtanDown ^ 2) 0 6 = q11EdgeS004G022082P04AtanH0 := by
  have hBridge1 : q11EdgeS004G022082P04AtanDown = N3.frac (47123655005) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47123655005 : Int) * (47123655005 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2220638861030261550025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G022082P04AtanDown * q11EdgeS004G022082P04AtanDown) = N3.frac (2220638861030261550025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P04AtanDown ^ 2) = (q11EdgeS004G022082P04AtanDown * q11EdgeS004G022082P04AtanDown) := pow_two q11EdgeS004G022082P04AtanDown
  have hBridge8 : (q11EdgeS004G022082P04AtanDown ^ 2) = N3.frac (2220638861030261550025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082P04AtanDown ^ 2)) = N3.frac (-2220638861030261550025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2220638861030261550025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082P04AtanH0 = N3.frac (249042357378213365782603886283549156719981559820006761235362284073274161843281854828783414754656470882925090385044118351) (((99 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_de14a6269802114d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082P04AtanH1 = N3.frac (274134571282619181973174017228222579174834195716966282759893266643033180608781930491780546188713) (((99 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3507e3a2f8adb701
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2220638861030261550025 : Int) * (274134571282619181973174017228222579174834195716966282759893266643033180608781930491780546188713 : Int) * (((99 * 2 ^ 390 : Nat) : Int) : Int) = (-608753882142054506396111790960780349003668197662308852758102936026731300924471605137376236294354617225704561539867825 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G022082P04AtanDown ^ 2)) * q11EdgeS004G022082P04AtanH1) = N3.frac (-608753882142054506396111790960780349003668197662308852758102936026731300924471605137376236294354617225704561539867825) (((99 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 390 : Nat) : Int) + (-608753882142054506396111790960780349003668197662308852758102936026731300924471605137376236294354617225704561539867825 : Int) * 1) * (((99 * 2 ^ 390 : Nat) : Int) : Int) = (249042357378213365782603886283549156719981559820006761235362284073274161843281854828783414754656470882925090385044118351 : Int) * 1 * ((99 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G022082P04AtanDown ^ 2)) * q11EdgeS004G022082P04AtanH1)) = N3.frac (249042357378213365782603886283549156719981559820006761235362284073274161843281854828783414754656470882925090385044118351) (((99 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (249042357378213365782603886283549156719981559820006761235362284073274161843281854828783414754656470882925090385044118351 : Int) * ((99 * 2 ^ 390 : Nat) : Int) = (249042357378213365782603886283549156719981559820006761235362284073274161843281854828783414754656470882925090385044118351 : Int) * ((99 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G022082P04AtanDown ^ 2)) * q11EdgeS004G022082P04AtanH1)) = q11EdgeS004G022082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082P04AtanDown ^ 2) 0 5 q11EdgeS004G022082P04AtanH1 q11EdgeS004G022082P04AtanH0 q11EdgeS004G022082P04AtanH1_exact hBridge33
theorem q11EdgeS004G022082P04AtanP0_exact : (q11EdgeS004G022082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G022082P04AtanP0 := by
  have hBridge1 : q11EdgeS004G022082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G022082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4566610bace00382 : q11EdgeS004G022082P04AtanP1 = N3.frac (2220638861030261550025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G022082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P04AtanP1_exact : (q11EdgeS004G022082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G022082P04AtanP1 := by
  have hBridge1 : q11EdgeS004G022082P04AtanP1 = N3.frac (2220638861030261550025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4566610bace00382
  have hBridge2 : q11EdgeS004G022082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G022082P04AtanDown = N3.frac (47123655005) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47123655005 : Int) * (47123655005 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2220638861030261550025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G022082P04AtanDown * q11EdgeS004G022082P04AtanDown) = N3.frac (2220638861030261550025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P04AtanDown ^ 2) = (q11EdgeS004G022082P04AtanDown * q11EdgeS004G022082P04AtanDown) := pow_two q11EdgeS004G022082P04AtanDown
  have hBridge10 : (q11EdgeS004G022082P04AtanDown ^ 2) = N3.frac (2220638861030261550025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2220638861030261550025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2220638861030261550025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082P04AtanP0 * (q11EdgeS004G022082P04AtanDown ^ 2)) = N3.frac (2220638861030261550025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2220638861030261550025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2220638861030261550025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082P04AtanP0 * (q11EdgeS004G022082P04AtanDown ^ 2)) = q11EdgeS004G022082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P04AtanDown ^ 2) 0 q11EdgeS004G022082P04AtanP0 q11EdgeS004G022082P04AtanP1 q11EdgeS004G022082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f0ae0f05b34b7f09 : q11EdgeS004G022082P04AtanP2 = N3.frac (4931236951117777268960136804459915577500625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G022082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P04AtanP2_exact : (q11EdgeS004G022082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G022082P04AtanP2 := by
  have hBridge1 : q11EdgeS004G022082P04AtanP2 = N3.frac (4931236951117777268960136804459915577500625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f0ae0f05b34b7f09
  have hBridge2 : q11EdgeS004G022082P04AtanP1 = N3.frac (2220638861030261550025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4566610bace00382
  have hBridge3 : q11EdgeS004G022082P04AtanDown = N3.frac (47123655005) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47123655005 : Int) * (47123655005 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2220638861030261550025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G022082P04AtanDown * q11EdgeS004G022082P04AtanDown) = N3.frac (2220638861030261550025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P04AtanDown ^ 2) = (q11EdgeS004G022082P04AtanDown * q11EdgeS004G022082P04AtanDown) := pow_two q11EdgeS004G022082P04AtanDown
  have hBridge10 : (q11EdgeS004G022082P04AtanDown ^ 2) = N3.frac (2220638861030261550025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2220638861030261550025 : Int) * (2220638861030261550025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (4931236951117777268960136804459915577500625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082P04AtanP1 * (q11EdgeS004G022082P04AtanDown ^ 2)) = N3.frac (4931236951117777268960136804459915577500625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4931236951117777268960136804459915577500625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (4931236951117777268960136804459915577500625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082P04AtanP1 * (q11EdgeS004G022082P04AtanDown ^ 2)) = q11EdgeS004G022082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P04AtanDown ^ 2) 1 q11EdgeS004G022082P04AtanP1 q11EdgeS004G022082P04AtanP2 q11EdgeS004G022082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2315d574e08869e9 : q11EdgeS004G022082P04AtanP3 = N3.frac (10950496406600520465076707944351491707816152505143936927906265625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G022082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P04AtanP3_exact : (q11EdgeS004G022082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G022082P04AtanP3 := by
  have hBridge1 : q11EdgeS004G022082P04AtanP3 = N3.frac (10950496406600520465076707944351491707816152505143936927906265625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2315d574e08869e9
  have hBridge2 : q11EdgeS004G022082P04AtanP2 = N3.frac (4931236951117777268960136804459915577500625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f0ae0f05b34b7f09
  have hBridge3 : q11EdgeS004G022082P04AtanDown = N3.frac (47123655005) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47123655005 : Int) * (47123655005 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2220638861030261550025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G022082P04AtanDown * q11EdgeS004G022082P04AtanDown) = N3.frac (2220638861030261550025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P04AtanDown ^ 2) = (q11EdgeS004G022082P04AtanDown * q11EdgeS004G022082P04AtanDown) := pow_two q11EdgeS004G022082P04AtanDown
  have hBridge10 : (q11EdgeS004G022082P04AtanDown ^ 2) = N3.frac (2220638861030261550025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4931236951117777268960136804459915577500625 : Int) * (2220638861030261550025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (10950496406600520465076707944351491707816152505143936927906265625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082P04AtanP2 * (q11EdgeS004G022082P04AtanDown ^ 2)) = N3.frac (10950496406600520465076707944351491707816152505143936927906265625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10950496406600520465076707944351491707816152505143936927906265625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (10950496406600520465076707944351491707816152505143936927906265625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082P04AtanP2 * (q11EdgeS004G022082P04AtanDown ^ 2)) = q11EdgeS004G022082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P04AtanDown ^ 2) 2 q11EdgeS004G022082P04AtanP2 q11EdgeS004G022082P04AtanP3 q11EdgeS004G022082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_fa41ce6be237079c : q11EdgeS004G022082P04AtanP4 = N3.frac (24317097868069351642382055397419302992616113278924579923179051129432733400721875390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G022082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P04AtanP4_exact : (q11EdgeS004G022082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G022082P04AtanP4 := by
  have hBridge1 : q11EdgeS004G022082P04AtanP4 = N3.frac (24317097868069351642382055397419302992616113278924579923179051129432733400721875390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fa41ce6be237079c
  have hBridge2 : q11EdgeS004G022082P04AtanP3 = N3.frac (10950496406600520465076707944351491707816152505143936927906265625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2315d574e08869e9
  have hBridge3 : q11EdgeS004G022082P04AtanDown = N3.frac (47123655005) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47123655005 : Int) * (47123655005 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2220638861030261550025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G022082P04AtanDown * q11EdgeS004G022082P04AtanDown) = N3.frac (2220638861030261550025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P04AtanDown ^ 2) = (q11EdgeS004G022082P04AtanDown * q11EdgeS004G022082P04AtanDown) := pow_two q11EdgeS004G022082P04AtanDown
  have hBridge10 : (q11EdgeS004G022082P04AtanDown ^ 2) = N3.frac (2220638861030261550025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10950496406600520465076707944351491707816152505143936927906265625 : Int) * (2220638861030261550025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (24317097868069351642382055397419302992616113278924579923179051129432733400721875390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082P04AtanP3 * (q11EdgeS004G022082P04AtanDown ^ 2)) = N3.frac (24317097868069351642382055397419302992616113278924579923179051129432733400721875390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24317097868069351642382055397419302992616113278924579923179051129432733400721875390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (24317097868069351642382055397419302992616113278924579923179051129432733400721875390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082P04AtanP3 * (q11EdgeS004G022082P04AtanDown ^ 2)) = q11EdgeS004G022082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P04AtanDown ^ 2) 3 q11EdgeS004G022082P04AtanP3 q11EdgeS004G022082P04AtanP4 q11EdgeS004G022082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e55f89584dc39641 : q11EdgeS004G022082P04AtanP5 = N3.frac (53999492513310926373745168359459363816508262695369739183123038552671662187881043356899863481370214853515625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G022082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P04AtanP5_exact : (q11EdgeS004G022082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G022082P04AtanP5 := by
  have hBridge1 : q11EdgeS004G022082P04AtanP5 = N3.frac (53999492513310926373745168359459363816508262695369739183123038552671662187881043356899863481370214853515625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e55f89584dc39641
  have hBridge2 : q11EdgeS004G022082P04AtanP4 = N3.frac (24317097868069351642382055397419302992616113278924579923179051129432733400721875390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fa41ce6be237079c
  have hBridge3 : q11EdgeS004G022082P04AtanDown = N3.frac (47123655005) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47123655005 : Int) * (47123655005 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2220638861030261550025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G022082P04AtanDown * q11EdgeS004G022082P04AtanDown) = N3.frac (2220638861030261550025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P04AtanDown ^ 2) = (q11EdgeS004G022082P04AtanDown * q11EdgeS004G022082P04AtanDown) := pow_two q11EdgeS004G022082P04AtanDown
  have hBridge10 : (q11EdgeS004G022082P04AtanDown ^ 2) = N3.frac (2220638861030261550025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24317097868069351642382055397419302992616113278924579923179051129432733400721875390625 : Int) * (2220638861030261550025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (53999492513310926373745168359459363816508262695369739183123038552671662187881043356899863481370214853515625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082P04AtanP4 * (q11EdgeS004G022082P04AtanDown ^ 2)) = N3.frac (53999492513310926373745168359459363816508262695369739183123038552671662187881043356899863481370214853515625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (53999492513310926373745168359459363816508262695369739183123038552671662187881043356899863481370214853515625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (53999492513310926373745168359459363816508262695369739183123038552671662187881043356899863481370214853515625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082P04AtanP4 * (q11EdgeS004G022082P04AtanDown ^ 2)) = q11EdgeS004G022082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P04AtanDown ^ 2) 4 q11EdgeS004G022082P04AtanP4 q11EdgeS004G022082P04AtanP5 q11EdgeS004G022082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9f08be44cccc5552 : q11EdgeS004G022082P04AtanP6 = N3.frac (119913371550970911225464502546841261500187348189022587305859187452625168894764605226256192474619467779293374758037786133056640625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G022082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P04AtanP6_exact : (q11EdgeS004G022082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G022082P04AtanP6 := by
  have hBridge1 : q11EdgeS004G022082P04AtanP6 = N3.frac (119913371550970911225464502546841261500187348189022587305859187452625168894764605226256192474619467779293374758037786133056640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9f08be44cccc5552
  have hBridge2 : q11EdgeS004G022082P04AtanP5 = N3.frac (53999492513310926373745168359459363816508262695369739183123038552671662187881043356899863481370214853515625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e55f89584dc39641
  have hBridge3 : q11EdgeS004G022082P04AtanDown = N3.frac (47123655005) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47123655005 : Int) * (47123655005 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2220638861030261550025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G022082P04AtanDown * q11EdgeS004G022082P04AtanDown) = N3.frac (2220638861030261550025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P04AtanDown ^ 2) = (q11EdgeS004G022082P04AtanDown * q11EdgeS004G022082P04AtanDown) := pow_two q11EdgeS004G022082P04AtanDown
  have hBridge10 : (q11EdgeS004G022082P04AtanDown ^ 2) = N3.frac (2220638861030261550025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (53999492513310926373745168359459363816508262695369739183123038552671662187881043356899863481370214853515625 : Int) * (2220638861030261550025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (119913371550970911225464502546841261500187348189022587305859187452625168894764605226256192474619467779293374758037786133056640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082P04AtanP5 * (q11EdgeS004G022082P04AtanDown ^ 2)) = N3.frac (119913371550970911225464502546841261500187348189022587305859187452625168894764605226256192474619467779293374758037786133056640625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (119913371550970911225464502546841261500187348189022587305859187452625168894764605226256192474619467779293374758037786133056640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (119913371550970911225464502546841261500187348189022587305859187452625168894764605226256192474619467779293374758037786133056640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082P04AtanP5 * (q11EdgeS004G022082P04AtanDown ^ 2)) = q11EdgeS004G022082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P04AtanDown ^ 2) 5 q11EdgeS004G022082P04AtanP5 q11EdgeS004G022082P04AtanP6 q11EdgeS004G022082P04AtanP5_exact hBridge19
def q11EdgeS004G022082P04AtanSeries : QI := ⟨((46110008317444299772649000955224404693750559493787567239506524610346359463684731917524581084485393208417259277411522425202085809059080102005389196536756985 : Rat) / (1287 * 2 ^ 507)), ((46110008317935859343141047165724494623725672107618904008583017792709030824712428557174408438214823620518926152924691481242307366160697417693278112941688071 : Rat) / (1287 * 2 ^ 507))⟩
def q11EdgeS004G022082P04AtanShifted : QI := ⟨((141205687914245594143265252521641636899147892325622875599444015879593747228409478245104266453568279753268430332283505471229781357744116532528608372869946988137582518054477 : Rat) / (613689422607421875 * 2 ^ 507)), ((28241137582895997602440672144121958814944782840556391997541548797262326037382260346140042748684651937551623579564245917250929685578712895009145682979605591600107248422999 : Rat) / (122737884521484375 * 2 ^ 507))⟩
def q11EdgeS004G022082P04AtanPositive : QI := ⟨((52539320628810534658904782054627338258609321560712883106698763446992058568451660038237070629174888211327690127180498413141889843786982192208710664602059252650328437026729 : Rat) / (122737884521484375 * 2 ^ 507)), ((262696603144287067164747679395066986709194826683841517533117048000753317519529958879033413532644953264118485066925884714136779412397399007133934659342135320535138455278003 : Rat) / (613689422607421875 * 2 ^ 507))⟩
def q11EdgeS004G022082P04AtanValue : QI := ⟨((561652696631 : Rat) / 549755813888), ((70206587079 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_4b19523972834733 : q11EdgeS004G022082P04AtanSeries.lo = N3.frac (46110008317444299772649000955224404693750559493787567239506524610346359463684731917524581084485393208417259277411522425202085809059080102005389196536756985) (((1287 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G022082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_49532f8b84bc39cc : q11EdgeS004G022082P04AtanSeries.hi = N3.frac (46110008317935859343141047165724494623725672107618904008583017792709030824712428557174408438214823620518926152924691481242307366160697417693278112941688071) (((1287 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G022082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P04AtanSeries_exact : atser q11EdgeS004G022082P04AtanRatio = q11EdgeS004G022082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G022082P04AtanRatio q11EdgeS004G022082P04AtanDown q11EdgeS004G022082P04AtanUp q11EdgeS004G022082P04AtanH0 q11EdgeS004G022082P04AtanP6 q11EdgeS004G022082P04AtanSeries
    q11EdgeS004G022082P04AtanDown_exact q11EdgeS004G022082P04AtanUp_exact q11EdgeS004G022082P04AtanH0_exact q11EdgeS004G022082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082P04AtanDown = N3.frac (47123655005) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G022082P04AtanUp = N3.frac (94247310011) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G022082P04AtanH0 = N3.frac (249042357378213365782603886283549156719981559820006761235362284073274161843281854828783414754656470882925090385044118351) (((99 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_de14a6269802114d
  have hBridge7 : q11EdgeS004G022082P04AtanP6 = N3.frac (119913371550970911225464502546841261500187348189022587305859187452625168894764605226256192474619467779293374758037786133056640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9f08be44cccc5552
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (47123655005 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47123655005 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G022082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (((99 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt15 : (47123655005 : Int) * (249042357378213365782603886283549156719981559820006761235362284073274161843281854828783414754656470882925090385044118351 : Int) * (((99 * 2 ^ 429 : Nat) : Int) : Int) = (11735786130722842952419297367798222068231088414919768513222619880857777743483349003928082980764258251177789704563261644876913496755 : Int) * 549755813888 * ((99 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G022082P04AtanDown * q11EdgeS004G022082P04AtanH0) = N3.frac (11735786130722842952419297367798222068231088414919768513222619880857777743483349003928082980764258251177789704563261644876913496755) (((99 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (47123655005 : Int) * (119913371550970911225464502546841261500187348189022587305859187452625168894764605226256192474619467779293374758037786133056640625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (5650756351454334993379270988891291459433817338925311932353800764627133240576744407367116781918845018288134474779947984488134158936767578125 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G022082P04AtanDown * q11EdgeS004G022082P04AtanP6) = N3.frac (5650756351454334993379270988891291459433817338925311932353800764627133240576744407367116781918845018288134474779947984488134158936767578125) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (5650756351454334993379270988891291459433817338925311932353800764627133240576744407367116781918845018288134474779947984488134158936767578125 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (5650756351454334993379270988891291459433817338925311932353800764627133240576744407367116781918845018288134474779947984488134158936767578125 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G022082P04AtanDown * q11EdgeS004G022082P04AtanP6) / (13 : Rat)) = N3.frac (5650756351454334993379270988891291459433817338925311932353800764627133240576744407367116781918845018288134474779947984488134158936767578125) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((99 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt32 : ((11735786130722842952419297367798222068231088414919768513222619880857777743483349003928082980764258251177789704563261644876913496755 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (5650756351454334993379270988891291459433817338925311932353800764627133240576744407367116781918845018288134474779947984488134158936767578125 : Int) * ((99 * 2 ^ 429 : Nat) : Int)) * (((1287 * 2 ^ 507 : Nat) : Int) : Int) = (46110008317444299772649000955224404693750559493787567239506524610346359463684731917524581084485393208417259277411522425202085809059080102005389196536756985 : Int) * ((99 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G022082P04AtanDown * q11EdgeS004G022082P04AtanH0) - ((q11EdgeS004G022082P04AtanDown * q11EdgeS004G022082P04AtanP6) / (13 : Rat))) = N3.frac (46110008317444299772649000955224404693750559493787567239506524610346359463684731917524581084485393208417259277411522425202085809059080102005389196536756985) (((1287 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((99 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt37 : ((11735786130722842952419297367798222068231088414919768513222619880857777743483349003928082980764258251177789704563261644876913496755 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (5650756351454334993379270988891291459433817338925311932353800764627133240576744407367116781918845018288134474779947984488134158936767578125 : Int) * ((99 * 2 ^ 429 : Nat) : Int)) * (((1287 * 2 ^ 507 : Nat) : Int) : Int) = (46110008317445418622406588913553093789406359969496535135339631822108965516236128089906215279878051897540079208725143475828092238760008752568858676517225735 : Int) * ((99 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G022082P04AtanDown * q11EdgeS004G022082P04AtanH0) + ((q11EdgeS004G022082P04AtanDown * q11EdgeS004G022082P04AtanP6) / (13 : Rat))) = N3.frac (46110008317445418622406588913553093789406359969496535135339631822108965516236128089906215279878051897540079208725143475828092238760008752568858676517225735) (((1287 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((94247310011 : Int) * 549755813888 - (47123655005 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G022082P04AtanUp - q11EdgeS004G022082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt47 : ((46110008317445418622406588913553093789406359969496535135339631822108965516236128089906215279878051897540079208725143475828092238760008752568858676517225735 : Int) * 1099511627776 + (1 : Int) * ((1287 * 2 ^ 507 : Nat) : Int)) * (((1287 * 2 ^ 507 : Nat) : Int) : Int) = (46110008317935859343141047165724494623725672107618904008583017792709030824712428557174408438214823620518926152924691481242307366160697417693278112941688071 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G022082P04AtanDown * q11EdgeS004G022082P04AtanH0) + ((q11EdgeS004G022082P04AtanDown * q11EdgeS004G022082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G022082P04AtanUp - q11EdgeS004G022082P04AtanDown)) = N3.frac (46110008317935859343141047165724494623725672107618904008583017792709030824712428557174408438214823620518926152924691481242307366160697417693278112941688071) (((1287 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G022082P04AtanSeries.lo = N3.frac (46110008317444299772649000955224404693750559493787567239506524610346359463684731917524581084485393208417259277411522425202085809059080102005389196536756985) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4b19523972834733
  have hBridge52 : q11EdgeS004G022082P04AtanSeries.hi = N3.frac (46110008317935859343141047165724494623725672107618904008583017792709030824712428557174408438214823620518926152924691481242307366160697417693278112941688071) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_49532f8b84bc39cc
  have hInt53 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt54 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt55 : (46110008317444299772649000955224404693750559493787567239506524610346359463684731917524581084485393208417259277411522425202085809059080102005389196536756985 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) = (46110008317444299772649000955224404693750559493787567239506524610346359463684731917524581084485393208417259277411522425202085809059080102005389196536756985 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G022082P04AtanDown * q11EdgeS004G022082P04AtanH0) - ((q11EdgeS004G022082P04AtanDown * q11EdgeS004G022082P04AtanP6) / (13 : Rat))) = q11EdgeS004G022082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt58 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt59 : (46110008317935859343141047165724494623725672107618904008583017792709030824712428557174408438214823620518926152924691481242307366160697417693278112941688071 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) = (46110008317935859343141047165724494623725672107618904008583017792709030824712428557174408438214823620518926152924691481242307366160697417693278112941688071 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G022082P04AtanDown * q11EdgeS004G022082P04AtanH0) + ((q11EdgeS004G022082P04AtanDown * q11EdgeS004G022082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G022082P04AtanUp - q11EdgeS004G022082P04AtanDown)) = q11EdgeS004G022082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_eebdf4e27958fe27 : q11EdgeS004G022082P04AtanShifted.lo = N3.frac (141205687914245594143265252521641636899147892325622875599444015879593747228409478245104266453568279753268430332283505471229781357744116532528608372869946988137582518054477) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G022082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c375f753314247a5 : q11EdgeS004G022082P04AtanShifted.hi = N3.frac (28241137582895997602440672144121958814944782840556391997541548797262326037382260346140042748684651937551623579564245917250929685578712895009145682979605591600107248422999) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G022082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P04AtanShifted_exact : atanS q11EdgeS004G022082P04AtanReduced = q11EdgeS004G022082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G022082P04AtanReduced q11EdgeS004G022082P04AtanRatio q11EdgeS004G022082P04AtanIndex q11EdgeS004G022082P04AtanSeries q11EdgeS004G022082P04AtanShifted
    q11EdgeS004G022082P04AtanIndex_exact q11EdgeS004G022082P04AtanRatio_exact q11EdgeS004G022082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G022082P04AtanSeries.lo = N3.frac (46110008317444299772649000955224404693750559493787567239506524610346359463684731917524581084485393208417259277411522425202085809059080102005389196536756985) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4b19523972834733
  have hBridge9 : q11EdgeS004G022082P04AtanSeries.hi = N3.frac (46110008317935859343141047165724494623725672107618904008583017792709030824712428557174408438214823620518926152924691481242307366160697417693278112941688071) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_49532f8b84bc39cc
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt12 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((463647609000806116214 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) + (46110008317444299772649000955224404693750559493787567239506524610346359463684731917524581084485393208417259277411522425202085809059080102005389196536756985 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (141205687914245594143265252521641636899147892325622875599444015879593747228409478245104266453568279753268430332283505471229781357744116532528608372869946988137582518054477 : Int) * 1000000000000000000000 * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G022082P04AtanSeries.lo) = N3.frac (141205687914245594143265252521641636899147892325622875599444015879593747228409478245104266453568279753268430332283505471229781357744116532528608372869946988137582518054477) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt17 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt18 : ((463647609000806116215 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) + (46110008317935859343141047165724494623725672107618904008583017792709030824712428557174408438214823620518926152924691481242307366160697417693278112941688071 : Int) * 1000000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (28241137582895997602440672144121958814944782840556391997541548797262326037382260346140042748684651937551623579564245917250929685578712895009145682979605591600107248422999 : Int) * 1000000000000000000000 * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G022082P04AtanSeries.hi) = N3.frac (28241137582895997602440672144121958814944782840556391997541548797262326037382260346140042748684651937551623579564245917250929685578712895009145682979605591600107248422999) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G022082P04AtanShifted.lo = N3.frac (141205687914245594143265252521641636899147892325622875599444015879593747228409478245104266453568279753268430332283505471229781357744116532528608372869946988137582518054477) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eebdf4e27958fe27
  have hBridge21 : q11EdgeS004G022082P04AtanShifted.hi = N3.frac (28241137582895997602440672144121958814944782840556391997541548797262326037382260346140042748684651937551623579564245917250929685578712895009145682979605591600107248422999) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c375f753314247a5
  have hInt22 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (141205687914245594143265252521641636899147892325622875599444015879593747228409478245104266453568279753268430332283505471229781357744116532528608372869946988137582518054477 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (141205687914245594143265252521641636899147892325622875599444015879593747228409478245104266453568279753268430332283505471229781357744116532528608372869946988137582518054477 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G022082P04AtanSeries.lo) = q11EdgeS004G022082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt27 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt28 : (28241137582895997602440672144121958814944782840556391997541548797262326037382260346140042748684651937551623579564245917250929685578712895009145682979605591600107248422999 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (28241137582895997602440672144121958814944782840556391997541548797262326037382260346140042748684651937551623579564245917250929685578712895009145682979605591600107248422999 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G022082P04AtanSeries.hi) = q11EdgeS004G022082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G022082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_059f7cc545525c63 : q11EdgeS004G022082P04AtanPositive.lo = N3.frac (52539320628810534658904782054627338258609321560712883106698763446992058568451660038237070629174888211327690127180498413141889843786982192208710664602059252650328437026729) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G022082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f2a50817f4ede991 : q11EdgeS004G022082P04AtanPositive.hi = N3.frac (262696603144287067164747679395066986709194826683841517533117048000753317519529958879033413532644953264118485066925884714136779412397399007133934659342135320535138455278003) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G022082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P04AtanPositive_exact : atanP q11EdgeS004G022082P04AtanMagnitude = q11EdgeS004G022082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G022082P04AtanMagnitude q11EdgeS004G022082P04AtanReduced q11EdgeS004G022082P04AtanShifted q11EdgeS004G022082P04AtanPositive
    q11EdgeS004G022082P04AtanReduced_exact q11EdgeS004G022082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082P04AtanMagnitude = N3.frac (7549286702146719877019) (4619745136950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4619745136950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4619745136949999999999 rfl
  have hInt7 : (1 : Int) * 4619745136950000000000 < (7549286702146719877019 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2929541565196719877018 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G022082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G022082P04AtanShifted.lo = N3.frac (141205687914245594143265252521641636899147892325622875599444015879593747228409478245104266453568279753268430332283505471229781357744116532528608372869946988137582518054477) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eebdf4e27958fe27
  have hBridge24 : q11EdgeS004G022082P04AtanShifted.hi = N3.frac (28241137582895997602440672144121958814944782840556391997541548797262326037382260346140042748684651937551623579564245917250929685578712895009145682979605591600107248422999) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c375f753314247a5
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt32 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) - (28241137582895997602440672144121958814944782840556391997541548797262326037382260346140042748684651937551623579564245917250929685578712895009145682979605591600107248422999 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (52539320628810534658904782054627338258609321560712883106698763446992058568451660038237070629174888211327690127180498413141889843786982192208710664602059252650328437026729 : Int) * 100000000000000000000 * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G022082P04AtanShifted.hi) = N3.frac (52539320628810534658904782054627338258609321560712883106698763446992058568451660038237070629174888211327690127180498413141889843786982192208710664602059252650328437026729) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) - (141205687914245594143265252521641636899147892325622875599444015879593747228409478245104266453568279753268430332283505471229781357744116532528608372869946988137582518054477 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (262696603144287067164747679395066986709194826683841517533117048000753317519529958879033413532644953264118485066925884714136779412397399007133934659342135320535138455278003 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G022082P04AtanShifted.lo) = N3.frac (262696603144287067164747679395066986709194826683841517533117048000753317519529958879033413532644953264118485066925884714136779412397399007133934659342135320535138455278003) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G022082P04AtanPositive.lo = N3.frac (52539320628810534658904782054627338258609321560712883106698763446992058568451660038237070629174888211327690127180498413141889843786982192208710664602059252650328437026729) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_059f7cc545525c63
  have hBridge46 : q11EdgeS004G022082P04AtanPositive.hi = N3.frac (262696603144287067164747679395066986709194826683841517533117048000753317519529958879033413532644953264118485066925884714136779412397399007133934659342135320535138455278003) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f2a50817f4ede991
  have hInt47 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (52539320628810534658904782054627338258609321560712883106698763446992058568451660038237070629174888211327690127180498413141889843786982192208710664602059252650328437026729 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (52539320628810534658904782054627338258609321560712883106698763446992058568451660038237070629174888211327690127180498413141889843786982192208710664602059252650328437026729 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G022082P04AtanShifted.hi) = q11EdgeS004G022082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (262696603144287067164747679395066986709194826683841517533117048000753317519529958879033413532644953264118485066925884714136779412397399007133934659342135320535138455278003 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (262696603144287067164747679395066986709194826683841517533117048000753317519529958879033413532644953264118485066925884714136779412397399007133934659342135320535138455278003 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G022082P04AtanShifted.lo) = q11EdgeS004G022082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G022082P04AtanValue_exact : atanI q11EdgeS004G022082P04AtanArgument = q11EdgeS004G022082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G022082P04AtanArgument q11EdgeS004G022082P04AtanMagnitude q11EdgeS004G022082P04AtanPositive q11EdgeS004G022082P04AtanValue
    q11EdgeS004G022082P04AtanMagnitude_exact q11EdgeS004G022082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082P04AtanArgument = N3.frac (7549286702146719877019) (4619745136950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4619745136950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4619745136949999999999 rfl
  have hInt7 : (0 : Int) * 4619745136950000000000 ≤ (7549286702146719877019 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7549286702146719877019 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G022082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G022082P04AtanPositive.lo = N3.frac (52539320628810534658904782054627338258609321560712883106698763446992058568451660038237070629174888211327690127180498413141889843786982192208710664602059252650328437026729) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_059f7cc545525c63
  have hBridge10 : q11EdgeS004G022082P04AtanPositive.hi = N3.frac (262696603144287067164747679395066986709194826683841517533117048000753317519529958879033413532644953264118485066925884714136779412397399007133934659342135320535138455278003) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f2a50817f4ede991
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1123305393262 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) ≤ (52539320628810534658904782054627338258609321560712883106698763446992058568451660038237070629174888211327690127180498413141889843786982192208710664602059252650328437026729 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 45823555014841110640913916752575878740963651175075738138958591495305084312438870303245551474436787774061716511044667564463195376303571318394983239721461936280712410824704 rfl
  have hInt13 : (52539320628810534658904782054627338258609321560712883106698763446992058568451660038237070629174888211327690127180498413141889843786982192208710664602059252650328437026729 : Int) * 1099511627776 < ((1123305393262 : Int)+1) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5602881903644418981973963372144825713416455187929930611834816594779439564182420616368323144989953562036808421476936578467256395846752178426718603632138063719287589175295 rfl
  have hBridge14 : (rdn q11EdgeS004G022082P04AtanPositive.lo) = N3.frac (1123305393262) 1099511627776 := root129_rdn_cert (1123305393262 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1123305393264 : Int)-1) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) < (262696603144287067164747679395066986709194826683841517533117048000753317519529958879033413532644953264118485066925884714136779412397399007133934659342135320535138455278003 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 229704376272230789709715515356955328569530205606073344941997499439601316606401043340548397278701932464872402298940824567436943172543135034656897751269602368251257136611327 rfl
  have hInt17 : (262696603144287067164747679395066986709194826683841517533117048000753317519529958879033413532644953264118485066925884714136779412397399007133934659342135320535138455278003 : Int) * 1099511627776 ≤ (1123305393264 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 27427808320196858404723885266648193702370326208954998811969541010821302776705411257520975818431774215620222363667196147215315688208482449451611465498397631748742863388672 rfl
  have hBridge18 : (rup q11EdgeS004G022082P04AtanPositive.hi) = N3.frac (1123305393264) 1099511627776 := root129_rup_cert (1123305393264 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G022082P04AtanValue.lo = N3.frac (561652696631) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G022082P04AtanValue.hi = N3.frac (70206587079) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1123305393262 : Int) * 549755813888 = (561652696631 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G022082P04AtanPositive.lo) = q11EdgeS004G022082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1123305393264 : Int) * 68719476736 = (70206587079 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G022082P04AtanPositive.hi) = q11EdgeS004G022082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G022082P04 : EV := ⟨⟨((64842019475 : Rat) / 1099511627776), ((64842019479 : Rat) / 1099511627776)⟩, ⟨((462047867007 : Rat) / 1099511627776), ((3609748961 : Rat) / 8589934592)⟩, ⟨((561652696631 : Rat) / 549755813888), ((70206587079 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS004G022082P04AtU_exact : edge q11EdgeS004G022082P04U q11EdgeS004G022082Y = q11EdgeS004G022082P04 := by
  refine q11Edge082_exact q11EdgeS004G022082P04U q11EdgeS004G022082Y q11EdgeS004G022082P04LogArgument q11EdgeS004G022082P04AtanArgument q11EdgeS004G022082P04LogValue q11EdgeS004G022082P04AtanValue q11EdgeS004G022082P04
    q11EdgeS004G022082P04LogArgument_exact q11EdgeS004G022082P04AtanArgument_exact q11EdgeS004G022082P04LogValue_exact q11EdgeS004G022082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082P04U = N3.frac (7549286702146719877019) (5813945009834792405000) := rfl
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
  have hInt18 : (0 : Int) * 5813945009834792405000 ≤ (7549286702146719877019 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7549286702146719877019 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G022082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1162789001966958481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1162789001966958480 rfl
  have hInt22 : (0 : Int) * 1162789001966958481 ≤ (923949027390000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 923949027390000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G022082P04LogValue.lo = N3.frac (462047867007) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G022082P04LogValue.hi = N3.frac (3609748961) (4294967296) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (462047867007 : Int) * (1099511627776 : Int) = (462047867007 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P04LogValue.lo) = N3.frac (462047867007) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3609748961 : Int) * (8589934592 : Int) = (3609748961 : Int) * 2 * 4294967296 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P04LogValue.hi) = N3.frac (3609748961) (8589934592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G022082P04AtanValue.lo = N3.frac (561652696631) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G022082P04AtanValue.hi = N3.frac (70206587079) (68719476736) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((462047867007 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-637463760769 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P04LogValue.lo) - (1 : Rat)) = N3.frac (-637463760769) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6392500141563604926060591841280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7549286702146719877019 : Int) * (-637463760769 : Int) * (6392500141563604926060591841280000 : Int) = (-4812396692273849598422096916867611 : Int) * 5813945009834792405000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G022082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P04LogValue.lo) - (1 : Rat))) = N3.frac (-4812396692273849598422096916867611) (6392500141563604926060591841280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1162789001966958481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4994140735596566348484837376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (923949027390000000 : Int) * (561652696631 : Int) * (4994140735596566348484837376 : Int) = (4054206740493618591586640625 : Int) * 1162789001966958481 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G022082Y * q11EdgeS004G022082P04AtanValue.lo) = N3.frac (4054206740493618591586640625) (4994140735596566348484837376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (6392500141563604926060591841280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4994140735596566348484837376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (6392500141563604926060591841280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4812396692273849598422096916867611 : Int) * 4994140735596566348484837376 + (4054206740493618591586640625 : Int) * 6392500141563604926060591841280000) * (6392500141563604926060591841280000 : Int) = (376987935557982198808803083132389 : Int) * 6392500141563604926060591841280000 * 4994140735596566348484837376 := rfl
  have hBridge57 : ((q11EdgeS004G022082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082P04AtanValue.lo)) = N3.frac (376987935557982198808803083132389) (6392500141563604926060591841280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3609748961 : Int) * 1 - (1 : Int) * 8589934592) * (8589934592 : Int) = (-4980185631 : Int) * 8589934592 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P04LogValue.hi) - (1 : Rat)) = N3.frac (-4980185631) (8589934592) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (49941407355965663484848373760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7549286702146719877019 : Int) * (-4980185631 : Int) * (49941407355965663484848373760000 : Int) = (-37596849158330471185312110913989 : Int) * 5813945009834792405000 * 8589934592 := rfl
  have hBridge67 : (q11EdgeS004G022082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P04LogValue.hi) - (1 : Rat))) = N3.frac (-37596849158330471185312110913989) (49941407355965663484848373760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1162789001966958481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (624267591949570793560604672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (923949027390000000 : Int) * (70206587079 : Int) * (624267591949570793560604672 : Int) = (506775842562604617920390625 : Int) * 1162789001966958481 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS004G022082Y * q11EdgeS004G022082P04AtanValue.hi) = N3.frac (506775842562604617920390625) (624267591949570793560604672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (49941407355965663484848373760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (624267591949570793560604672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (49941407355965663484848373760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-37596849158330471185312110913989 : Int) * 624267591949570793560604672 + (506775842562604617920390625 : Int) * 49941407355965663484848373760000) * (49941407355965663484848373760000 : Int) = (2945218246677898248319139086011 : Int) * 49941407355965663484848373760000 * 624267591949570793560604672 := rfl
  have hBridge77 : ((q11EdgeS004G022082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082P04AtanValue.hi)) = N3.frac (2945218246677898248319139086011) (49941407355965663484848373760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (6392500141563604926060591841280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (64842019475 : Int) * 6392500141563604926060591841280000 ≤ (376987935557982198808803083132389 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4063270675471894930836609369636864 rfl
  have hInt80 : (376987935557982198808803083132389 : Int) * 1099511627776 < ((64842019475 : Int)+1) * 6392500141563604926060591841280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2329229466091709995223982471643135 rfl
  have hBridge81 : (rdn ((q11EdgeS004G022082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082P04AtanValue.lo))) = N3.frac (64842019475) 1099511627776 := root129_rdn_cert (64842019475 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (49941407355965663484848373760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((64842019479 : Int)-1) * 49941407355965663484848373760000 < (2945218246677898248319139086011 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26134576188144063172355383361535 rfl
  have hInt84 : (2945218246677898248319139086011 : Int) * 1099511627776 ≤ (64842019479 : Int) * 49941407355965663484848373760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23806831167821600312492990398464 rfl
  have hBridge85 : (rup ((q11EdgeS004G022082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082P04AtanValue.hi))) = N3.frac (64842019479) 1099511627776 := root129_rup_cert (64842019479 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G022082P04.g.lo = N3.frac (64842019475) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (64842019475 : Int) * 1099511627776 = (64842019475 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G022082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082P04AtanValue.lo))) = q11EdgeS004G022082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G022082P04.g.hi = N3.frac (64842019479) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (64842019479 : Int) * 1099511627776 = (64842019479 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G022082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082P04AtanValue.hi))) = q11EdgeS004G022082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G022082P04.l.lo = N3.frac (462047867007) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (462047867007 : Int) * 1099511627776 = (462047867007 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P04LogValue.lo) = q11EdgeS004G022082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G022082P04.l.hi = N3.frac (3609748961) (8589934592) := rfl
  have hInt102 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3609748961 : Int) * 8589934592 = (3609748961 : Int) * 8589934592 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P04LogValue.hi) = q11EdgeS004G022082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G022082P04.a.lo = N3.frac (561652696631) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (561652696631 : Int) * 549755813888 = (561652696631 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G022082P04AtanValue.lo = q11EdgeS004G022082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G022082P04.a.hi = N3.frac (70206587079) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (70206587079 : Int) * 68719476736 = (70206587079 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS004G022082P04AtanValue.hi = q11EdgeS004G022082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G022082P04_exact : edge (q11EdgeS004G022082X - pinnedEdge 4) q11EdgeS004G022082Y = q11EdgeS004G022082P04 := by
  rw [q11EdgeS004G022082P04U_exact]
  exact q11EdgeS004G022082P04AtU_exact

end Li2Lean.P0.Q11Data
end
