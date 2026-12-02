/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G003.Coordinates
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
def q11EdgeS001G003082F01U : Rat := ((1221219894323151891061 : Rat) / 312848121442548445000)
def q11EdgeS001G003082F01LogArgument : Rat := ((1491948525183421616281911329764300411705721 : Rat) / 97873947090131540135292816171918025000000)
def q11EdgeS001G003082F01AtanArgument : Rat := ((1221219894323151891061 : Rat) / 23885034912500000000)
theorem q11EdgeS001G003082F01U_exact : q11EdgeS001G003082X + frequencyEdge 1 = q11EdgeS001G003082F01U := by
  have hBridge1 : q11EdgeS001G003082X = N3.frac (751947712159329223561) (312848121442548445000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751947712159329223561 : Int) * 2 + (3 : Int) * 312848121442548445000) * (312848121442548445000 : Int) = (1221219894323151891061 : Int) * 312848121442548445000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G003082X + frequencyEdge 1) = N3.frac (1221219894323151891061) (312848121442548445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G003082F01U = N3.frac (1221219894323151891061) (312848121442548445000) := rfl
  have hInt9 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1221219894323151891061 : Int) * 312848121442548445000 = (1221219894323151891061 : Int) * 312848121442548445000 := rfl
  have hBridge12 : (q11EdgeS001G003082X + frequencyEdge 1) = q11EdgeS001G003082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G003082F01LogArgument_exact : q11EdgeS001G003082F01U ^ 2 + q11EdgeS001G003082Y ^ 2 = q11EdgeS001G003082F01LogArgument := by
  have hBridge1 : q11EdgeS001G003082F01U = N3.frac (1221219894323151891061) (312848121442548445000) := rfl
  have hInt2 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1221219894323151891061 : Int) * (1221219894323151891061 : Int) * (97873947090131540135292816171918025000000 : Int) = (1491378030290650272399255079764300411705721 : Int) * 312848121442548445000 * 312848121442548445000 := rfl
  have hBridge6 : (q11EdgeS001G003082F01U * q11EdgeS001G003082F01U) = N3.frac (1491378030290650272399255079764300411705721) (97873947090131540135292816171918025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082F01U ^ 2) = (q11EdgeS001G003082F01U * q11EdgeS001G003082F01U) := pow_two q11EdgeS001G003082F01U
  have hBridge8 : (q11EdgeS001G003082F01U ^ 2) = N3.frac (1491378030290650272399255079764300411705721) (97873947090131540135292816171918025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082Y = N3.frac (4777006982500000) (62569624288509689) := rfl
  have hInt10 : (62569624288509689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62569624288509689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3914957883605261605411712646876721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4777006982500000 : Int) * (4777006982500000 : Int) * (3914957883605261605411712646876721 : Int) = (22819795710853755306250000000000 : Int) * 62569624288509689 * 62569624288509689 := rfl
  have hBridge14 : (q11EdgeS001G003082Y * q11EdgeS001G003082Y) = N3.frac (22819795710853755306250000000000) (3914957883605261605411712646876721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G003082Y ^ 2) = (q11EdgeS001G003082Y * q11EdgeS001G003082Y) := pow_two q11EdgeS001G003082Y
  have hBridge16 : (q11EdgeS001G003082Y ^ 2) = N3.frac (22819795710853755306250000000000) (3914957883605261605411712646876721) := hBridge15.trans hBridge14
  have hInt17 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3914957883605261605411712646876721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1491378030290650272399255079764300411705721 : Int) * 3914957883605261605411712646876721 + (22819795710853755306250000000000 : Int) * 97873947090131540135292816171918025000000) * (97873947090131540135292816171918025000000 : Int) = (1491948525183421616281911329764300411705721 : Int) * 97873947090131540135292816171918025000000 * 3914957883605261605411712646876721 := rfl
  have hBridge21 : ((q11EdgeS001G003082F01U ^ 2) + (q11EdgeS001G003082Y ^ 2)) = N3.frac (1491948525183421616281911329764300411705721) (97873947090131540135292816171918025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G003082F01LogArgument = N3.frac (1491948525183421616281911329764300411705721) (97873947090131540135292816171918025000000) := rfl
  have hInt23 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1491948525183421616281911329764300411705721 : Int) * 97873947090131540135292816171918025000000 = (1491948525183421616281911329764300411705721 : Int) * 97873947090131540135292816171918025000000 := rfl
  have hBridge26 : ((q11EdgeS001G003082F01U ^ 2) + (q11EdgeS001G003082Y ^ 2)) = q11EdgeS001G003082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G003082F01AtanArgument_exact : q11EdgeS001G003082F01U / q11EdgeS001G003082Y = q11EdgeS001G003082F01AtanArgument := by
  have hBridge1 : q11EdgeS001G003082F01U = N3.frac (1221219894323151891061) (312848121442548445000) := rfl
  have hBridge2 : q11EdgeS001G003082Y = N3.frac (4777006982500000) (62569624288509689) := rfl
  have hInt3 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62569624288509689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23885034912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4777006982500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1221219894323151891061 : Int) * 62569624288509689 * (23885034912500000000 : Int) = (1221219894323151891061 : Int) * 312848121442548445000 * (4777006982500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G003082F01U / q11EdgeS001G003082Y) = N3.frac (1221219894323151891061) (23885034912500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G003082F01AtanArgument = N3.frac (1221219894323151891061) (23885034912500000000) := rfl
  have hInt10 : (23885034912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (23885034912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1221219894323151891061 : Int) * 23885034912500000000 = (1221219894323151891061 : Int) * 23885034912500000000 := rfl
  have hBridge13 : (q11EdgeS001G003082F01U / q11EdgeS001G003082Y) = q11EdgeS001G003082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G003082F01LogK : Int := 4
def q11EdgeS001G003082F01LogDown : Rat := ((65470641713 : Rat) / 68719476736)
def q11EdgeS001G003082F01LogUp : Rat := ((1047530267409 : Rat) / 1099511627776)
def q11EdgeS001G003082F01LogY : Rat := ((-3248835023 : Rat) / 134190118449)
theorem q11EdgeS001G003082F01LogK_exact : logRed q11EdgeS001G003082F01LogArgument = q11EdgeS001G003082F01LogK := by
  have hBridge1 : q11EdgeS001G003082F01LogArgument = N3.frac (1491948525183421616281911329764300411705721) (97873947090131540135292816171918025000000) := rfl
  have hInt2 : (97873947090131540135292816171918025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-7208440782863971251178654822391235875319 : Int) * 1491948525183421616281911329764300411705721 + (109882383561807950576888674224460716432451 : Int) * 97873947090131540135292816171918025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G003082F01LogArgument.num = (1491948525183421616281911329764300411705721 : Int) ∧ q11EdgeS001G003082F01LogArgument.den = (97873947090131540135292816171918025000000 : Nat) := N3.canonical hInt2 (-7208440782863971251178654822391235875319) (109882383561807950576888674224460716432451) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1491948525183421616281911329764300411705721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1491948525183421616281911329764300411705721 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1491948525183421616281911329764300411705721 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97873947090131540135292816171918025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97873947090131540135292816171918025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97873947090131540135292816171918025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1565983153442104642164685058750688400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1491948525183421616281911329764300411705721 : Int) * 1 * (1565983153442104642164685058750688400000000 : Int) = (1491948525183421616281911329764300411705721 : Int) * 97873947090131540135292816171918025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS001G003082F01LogArgument / pow2z (4 : Int)) = N3.frac (1491948525183421616281911329764300411705721) (1565983153442104642164685058750688400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1565983153442104642164685058750688400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1565983153442104642164685058750688399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1491948525183421616281911329764300411705721 : Int) * 3 ≤ (4 : Int) * 1565983153442104642164685058750688400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1788087038218153719813006245709852364882837 rfl
  have hBridge42 : (q11EdgeS001G003082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1565983153442104642164685058750688400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1565983153442104642164685058750688399999999 rfl
  have hInt45 : (2 : Int) * 1565983153442104642164685058750688400000000 ≤ (1491948525183421616281911329764300411705721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1343879268666055564516363871791524435117163 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G003082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 136 = 4 := rfl
  have he : (Nat.log2 q11EdgeS001G003082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G003082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1491948525183421616281911329764300411705721 : Int) - (Nat.log2 97873947090131540135292816171918025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G003082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS001G003082F01LogDown_exact : rdn (q11EdgeS001G003082F01LogArgument / pow2z q11EdgeS001G003082F01LogK) = q11EdgeS001G003082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G003082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS001G003082F01LogK]
  have hBridge8 : pow2z q11EdgeS001G003082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082F01LogArgument = N3.frac (1491948525183421616281911329764300411705721) (97873947090131540135292816171918025000000) := rfl
  have hInt10 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1565983153442104642164685058750688400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1491948525183421616281911329764300411705721 : Int) * 1 * (1565983153442104642164685058750688400000000 : Int) = (1491948525183421616281911329764300411705721 : Int) * 97873947090131540135292816171918025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082F01LogArgument / pow2z q11EdgeS001G003082F01LogK) = N3.frac (1491948525183421616281911329764300411705721) (1565983153442104642164685058750688400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1565983153442104642164685058750688400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1047530267408 : Int) * 1565983153442104642164685058750688400000000 ≤ (1491948525183421616281911329764300411705721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 795458834338499526431854032340594201706496 rfl
  have hInt18 : (1491948525183421616281911329764300411705721 : Int) * 1099511627776 < ((1047530267408 : Int)+1) * 1565983153442104642164685058750688400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 770524319103605115732831026410094198293503 rfl
  have hBridge19 : (rdn (q11EdgeS001G003082F01LogArgument / pow2z q11EdgeS001G003082F01LogK)) = N3.frac (1047530267408) 1099511627776 := root129_rdn_cert (1047530267408 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G003082F01LogDown = N3.frac (65470641713) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1047530267408 : Int) * 68719476736 = (65470641713 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G003082F01LogArgument / pow2z q11EdgeS001G003082F01LogK)) = q11EdgeS001G003082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G003082F01LogUp_exact : rup (q11EdgeS001G003082F01LogArgument / pow2z q11EdgeS001G003082F01LogK) = q11EdgeS001G003082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G003082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS001G003082F01LogK]
  have hBridge8 : pow2z q11EdgeS001G003082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082F01LogArgument = N3.frac (1491948525183421616281911329764300411705721) (97873947090131540135292816171918025000000) := rfl
  have hInt10 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1565983153442104642164685058750688400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1491948525183421616281911329764300411705721 : Int) * 1 * (1565983153442104642164685058750688400000000 : Int) = (1491948525183421616281911329764300411705721 : Int) * 97873947090131540135292816171918025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082F01LogArgument / pow2z q11EdgeS001G003082F01LogK) = N3.frac (1491948525183421616281911329764300411705721) (1565983153442104642164685058750688400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1565983153442104642164685058750688400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1047530267409 : Int)-1) * 1565983153442104642164685058750688400000000 < (1491948525183421616281911329764300411705721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 795458834338499526431854032340594201706495 rfl
  have hInt18 : (1491948525183421616281911329764300411705721 : Int) * 1099511627776 ≤ (1047530267409 : Int) * 1565983153442104642164685058750688400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 770524319103605115732831026410094198293504 rfl
  have hBridge19 : (rup (q11EdgeS001G003082F01LogArgument / pow2z q11EdgeS001G003082F01LogK)) = N3.frac (1047530267409) 1099511627776 := root129_rup_cert (1047530267409 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G003082F01LogUp = N3.frac (1047530267409) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1047530267409 : Int) * 1099511627776 = (1047530267409 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G003082F01LogArgument / pow2z q11EdgeS001G003082F01LogK)) = q11EdgeS001G003082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G003082F01LogY_exact : logCoordinate q11EdgeS001G003082F01LogDown = q11EdgeS001G003082F01LogY := by
  have hBridge1 : q11EdgeS001G003082F01LogDown = N3.frac (65470641713) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((65470641713 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-3248835023 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS001G003082F01LogDown - (1 : Rat)) = N3.frac (-3248835023) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((65470641713 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (134190118449 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS001G003082F01LogDown + (1 : Rat)) = N3.frac (134190118449) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (134190118449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (134190118449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-3248835023 : Int) * 68719476736 * (134190118449 : Int) = (-3248835023 : Int) * 68719476736 * (134190118449 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G003082F01LogDown - (1 : Rat)) / (q11EdgeS001G003082F01LogDown + (1 : Rat))) = N3.frac (-3248835023) (134190118449) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G003082F01LogDown = ((q11EdgeS001G003082F01LogDown - (1 : Rat)) / (q11EdgeS001G003082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G003082F01LogDown = N3.frac (-3248835023) (134190118449) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G003082F01LogY = N3.frac (-3248835023) (134190118449) := rfl
  have hInt23 : (134190118449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (134190118449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-3248835023 : Int) * 134190118449 = (-3248835023 : Int) * 134190118449 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G003082F01LogDown = q11EdgeS001G003082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G003082F01LogH0 : Rat := ((104148478190019879603165031619671749249281812301877336450235112255029281211263380864563161439751165150038475986196 : Rat) / 104128125874946285601389409213110280654355089663437151622941578346791226067862334228499976232577157413230443540055)
def q11EdgeS001G003082F01LogH1 : Rat := ((1928228513970107971849380005001057378901981395274663254877072972498330227670877591633515229 : Rat) / 5782650963879031805212604163952834399791540234094626782839886842464410487416266692265232055)
def q11EdgeS001G003082F01LogH2 : Rat := ((64253646487693821354993411583343119791575233971139988628376676709536 : Rat) / 321133717610648825135481907383161492960028743376443447989535011724055)
def q11EdgeS001G003082F01LogH3 : Rat := ((3568394611263859157615326205781367322912354935 : Rat) / 24967374189252654139465200265796493995724222477)
def q11EdgeS001G003082F01LogH4 : Rat := ((22019095682664799390708 : Rat) / 198076866782923151821611)
def q11EdgeS001G003082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G003082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G003082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G003082F01LogP1 : Rat := ((10554929006671410529 : Rat) / 18006987889356650165601)
def q11EdgeS001G003082F01LogP2 : Rat := ((111406526335873528971402600446452059841 : Rat) / 324251612847437066746301302153201220723691201)
def q11EdgeS001G003082F01LogP3 : Rat := ((1175887976355013924069059929719871642041946661716985465889 : Rat) / 5838794865648160457008761952421118053818704425026244508900636576801)
def q11EdgeS001G003082F01LogP4 : Rat := ((12411414110225682188939661589914168009131313729456961705125414936271844945281 : Rat) / 105139108434164214640229166617324261814391640619902305142543397135716554316659394404822401)
def q11EdgeS001G003082F01LogP5 : Rat := ((131001594805831888255561496087070985107102628753537053911619122519812334567787690423203092263649 : Rat) / 1893238652271750647297989258420186920988274357517039120417119606305295019415678804154545022410493771149644428001)
def q11EdgeS001G003082F01LogP6 : Rat := ((1382712532936289785376804016244916473567803313020868773056237360696536734103661779430498053549214051554066382560321 : Rat) / 34091525483119320121577737073637403971561935115830421904677959260479856538974355475562657458608539052641097681351039161287823571393601)
theorem q11EdgeS001G003082F01LogH6_exact : hsum (q11EdgeS001G003082F01LogY ^ 2) 6 0 = q11EdgeS001G003082F01LogH6 := by
  have hBridge1 : q11EdgeS001G003082F01LogY = N3.frac (-3248835023) (134190118449) := rfl
  have hInt2 : (134190118449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (134190118449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (18006987889356650165601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3248835023 : Int) * (-3248835023 : Int) * (18006987889356650165601 : Int) = (10554929006671410529 : Int) * 134190118449 * 134190118449 := rfl
  have hBridge6 : (q11EdgeS001G003082F01LogY * q11EdgeS001G003082F01LogY) = N3.frac (10554929006671410529) (18006987889356650165601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082F01LogY ^ 2) = (q11EdgeS001G003082F01LogY * q11EdgeS001G003082F01LogY) := pow_two q11EdgeS001G003082F01LogY
  have hBridge8 : (q11EdgeS001G003082F01LogY ^ 2) = N3.frac (10554929006671410529) (18006987889356650165601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G003082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G003082F01LogH5_exact : hsum (q11EdgeS001G003082F01LogY ^ 2) 5 1 = q11EdgeS001G003082F01LogH5 := by
  have hBridge1 : q11EdgeS001G003082F01LogY = N3.frac (-3248835023) (134190118449) := rfl
  have hInt2 : (134190118449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (134190118449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (18006987889356650165601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3248835023 : Int) * (-3248835023 : Int) * (18006987889356650165601 : Int) = (10554929006671410529 : Int) * 134190118449 * 134190118449 := rfl
  have hBridge6 : (q11EdgeS001G003082F01LogY * q11EdgeS001G003082F01LogY) = N3.frac (10554929006671410529) (18006987889356650165601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082F01LogY ^ 2) = (q11EdgeS001G003082F01LogY * q11EdgeS001G003082F01LogY) := pow_two q11EdgeS001G003082F01LogY
  have hBridge8 : (q11EdgeS001G003082F01LogY ^ 2) = N3.frac (10554929006671410529) (18006987889356650165601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (18006987889356650165601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10554929006671410529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 18006987889356650165601 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G003082F01LogY ^ 2) * q11EdgeS001G003082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G003082F01LogY ^ 2) * q11EdgeS001G003082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G003082F01LogY ^ 2) * q11EdgeS001G003082F01LogH6)) = q11EdgeS001G003082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082F01LogY ^ 2) 5 0 q11EdgeS001G003082F01LogH6 q11EdgeS001G003082F01LogH5 q11EdgeS001G003082F01LogH6_exact hBridge32
theorem q11EdgeS001G003082F01LogH4_exact : hsum (q11EdgeS001G003082F01LogY ^ 2) 4 2 = q11EdgeS001G003082F01LogH4 := by
  have hBridge1 : q11EdgeS001G003082F01LogY = N3.frac (-3248835023) (134190118449) := rfl
  have hInt2 : (134190118449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (134190118449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (18006987889356650165601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3248835023 : Int) * (-3248835023 : Int) * (18006987889356650165601 : Int) = (10554929006671410529 : Int) * 134190118449 * 134190118449 := rfl
  have hBridge6 : (q11EdgeS001G003082F01LogY * q11EdgeS001G003082F01LogY) = N3.frac (10554929006671410529) (18006987889356650165601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082F01LogY ^ 2) = (q11EdgeS001G003082F01LogY * q11EdgeS001G003082F01LogY) := pow_two q11EdgeS001G003082F01LogY
  have hBridge8 : (q11EdgeS001G003082F01LogY ^ 2) = N3.frac (10554929006671410529) (18006987889356650165601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082F01LogH4 = N3.frac (22019095682664799390708) (198076866782923151821611) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (18006987889356650165601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (198076866782923151821611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10554929006671410529 : Int) * (1 : Int) * (198076866782923151821611 : Int) = (10554929006671410529 : Int) * 18006987889356650165601 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G003082F01LogY ^ 2) * q11EdgeS001G003082F01LogH5) = N3.frac (10554929006671410529) (198076866782923151821611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (198076866782923151821611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (198076866782923151821611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 198076866782923151821611 + (10554929006671410529 : Int) * 9) * (198076866782923151821611 : Int) = (22019095682664799390708 : Int) * 9 * 198076866782923151821611 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G003082F01LogY ^ 2) * q11EdgeS001G003082F01LogH5)) = N3.frac (22019095682664799390708) (198076866782923151821611) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (198076866782923151821611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (198076866782923151821611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22019095682664799390708 : Int) * 198076866782923151821611 = (22019095682664799390708 : Int) * 198076866782923151821611 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G003082F01LogY ^ 2) * q11EdgeS001G003082F01LogH5)) = q11EdgeS001G003082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082F01LogY ^ 2) 4 1 q11EdgeS001G003082F01LogH5 q11EdgeS001G003082F01LogH4 q11EdgeS001G003082F01LogH5_exact hBridge32
theorem q11EdgeS001G003082F01LogH3_exact : hsum (q11EdgeS001G003082F01LogY ^ 2) 3 3 = q11EdgeS001G003082F01LogH3 := by
  have hBridge1 : q11EdgeS001G003082F01LogY = N3.frac (-3248835023) (134190118449) := rfl
  have hInt2 : (134190118449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (134190118449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (18006987889356650165601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3248835023 : Int) * (-3248835023 : Int) * (18006987889356650165601 : Int) = (10554929006671410529 : Int) * 134190118449 * 134190118449 := rfl
  have hBridge6 : (q11EdgeS001G003082F01LogY * q11EdgeS001G003082F01LogY) = N3.frac (10554929006671410529) (18006987889356650165601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082F01LogY ^ 2) = (q11EdgeS001G003082F01LogY * q11EdgeS001G003082F01LogY) := pow_two q11EdgeS001G003082F01LogY
  have hBridge8 : (q11EdgeS001G003082F01LogY ^ 2) = N3.frac (10554929006671410529) (18006987889356650165601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082F01LogH3 = N3.frac (3568394611263859157615326205781367322912354935) (24967374189252654139465200265796493995724222477) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082F01LogH4 = N3.frac (22019095682664799390708) (198076866782923151821611) := rfl
  have hInt19 : (18006987889356650165601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (198076866782923151821611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3566767741321807734209314323685213427960603211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10554929006671410529 : Int) * (22019095682664799390708 : Int) * (3566767741321807734209314323685213427960603211 : Int) = (232409991721631915144554585164842135964532 : Int) * 18006987889356650165601 * 198076866782923151821611 := rfl
  have hBridge23 : ((q11EdgeS001G003082F01LogY ^ 2) * q11EdgeS001G003082F01LogH4) = N3.frac (232409991721631915144554585164842135964532) (3566767741321807734209314323685213427960603211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3566767741321807734209314323685213427960603211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24967374189252654139465200265796493995724222477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3566767741321807734209314323685213427960603211 + (232409991721631915144554585164842135964532 : Int) * 7) * (24967374189252654139465200265796493995724222477 : Int) = (3568394611263859157615326205781367322912354935 : Int) * 7 * 3566767741321807734209314323685213427960603211 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G003082F01LogY ^ 2) * q11EdgeS001G003082F01LogH4)) = N3.frac (3568394611263859157615326205781367322912354935) (24967374189252654139465200265796493995724222477) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24967374189252654139465200265796493995724222477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24967374189252654139465200265796493995724222477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3568394611263859157615326205781367322912354935 : Int) * 24967374189252654139465200265796493995724222477 = (3568394611263859157615326205781367322912354935 : Int) * 24967374189252654139465200265796493995724222477 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G003082F01LogY ^ 2) * q11EdgeS001G003082F01LogH4)) = q11EdgeS001G003082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082F01LogY ^ 2) 3 2 q11EdgeS001G003082F01LogH4 q11EdgeS001G003082F01LogH3 q11EdgeS001G003082F01LogH4_exact hBridge32
theorem q11EdgeS001G003082F01LogH2_exact : hsum (q11EdgeS001G003082F01LogY ^ 2) 2 4 = q11EdgeS001G003082F01LogH2 := by
  have hBridge1 : q11EdgeS001G003082F01LogY = N3.frac (-3248835023) (134190118449) := rfl
  have hInt2 : (134190118449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (134190118449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (18006987889356650165601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3248835023 : Int) * (-3248835023 : Int) * (18006987889356650165601 : Int) = (10554929006671410529 : Int) * 134190118449 * 134190118449 := rfl
  have hBridge6 : (q11EdgeS001G003082F01LogY * q11EdgeS001G003082F01LogY) = N3.frac (10554929006671410529) (18006987889356650165601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082F01LogY ^ 2) = (q11EdgeS001G003082F01LogY * q11EdgeS001G003082F01LogY) := pow_two q11EdgeS001G003082F01LogY
  have hBridge8 : (q11EdgeS001G003082F01LogY ^ 2) = N3.frac (10554929006671410529) (18006987889356650165601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082F01LogH2 = N3.frac (64253646487693821354993411583343119791575233971139988628376676709536) (321133717610648825135481907383161492960028743376443447989535011724055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082F01LogH3 = N3.frac (3568394611263859157615326205781367322912354935) (24967374189252654139465200265796493995724222477) := rfl
  have hInt19 : (18006987889356650165601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24967374189252654139465200265796493995724222477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (64226743522129765027096381476632298592005748675288689597907002344811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10554929006671410529 : Int) * (3568394611263859157615326205781367322912354935 : Int) * (64226743522129765027096381476632298592005748675288689597907002344811 : Int) = (5380593112811265579406021342164239913897059170259806093934872945 : Int) * 18006987889356650165601 * 24967374189252654139465200265796493995724222477 := rfl
  have hBridge23 : ((q11EdgeS001G003082F01LogY ^ 2) * q11EdgeS001G003082F01LogH3) = N3.frac (5380593112811265579406021342164239913897059170259806093934872945) (64226743522129765027096381476632298592005748675288689597907002344811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (64226743522129765027096381476632298592005748675288689597907002344811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (321133717610648825135481907383161492960028743376443447989535011724055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 64226743522129765027096381476632298592005748675288689597907002344811 + (5380593112811265579406021342164239913897059170259806093934872945 : Int) * 5) * (321133717610648825135481907383161492960028743376443447989535011724055 : Int) = (64253646487693821354993411583343119791575233971139988628376676709536 : Int) * 5 * 64226743522129765027096381476632298592005748675288689597907002344811 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G003082F01LogY ^ 2) * q11EdgeS001G003082F01LogH3)) = N3.frac (64253646487693821354993411583343119791575233971139988628376676709536) (321133717610648825135481907383161492960028743376443447989535011724055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (321133717610648825135481907383161492960028743376443447989535011724055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (321133717610648825135481907383161492960028743376443447989535011724055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (64253646487693821354993411583343119791575233971139988628376676709536 : Int) * 321133717610648825135481907383161492960028743376443447989535011724055 = (64253646487693821354993411583343119791575233971139988628376676709536 : Int) * 321133717610648825135481907383161492960028743376443447989535011724055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G003082F01LogY ^ 2) * q11EdgeS001G003082F01LogH3)) = q11EdgeS001G003082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082F01LogY ^ 2) 2 3 q11EdgeS001G003082F01LogH3 q11EdgeS001G003082F01LogH2 q11EdgeS001G003082F01LogH3_exact hBridge32
theorem q11EdgeS001G003082F01LogH1_exact : hsum (q11EdgeS001G003082F01LogY ^ 2) 1 5 = q11EdgeS001G003082F01LogH1 := by
  have hBridge1 : q11EdgeS001G003082F01LogY = N3.frac (-3248835023) (134190118449) := rfl
  have hInt2 : (134190118449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (134190118449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (18006987889356650165601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3248835023 : Int) * (-3248835023 : Int) * (18006987889356650165601 : Int) = (10554929006671410529 : Int) * 134190118449 * 134190118449 := rfl
  have hBridge6 : (q11EdgeS001G003082F01LogY * q11EdgeS001G003082F01LogY) = N3.frac (10554929006671410529) (18006987889356650165601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082F01LogY ^ 2) = (q11EdgeS001G003082F01LogY * q11EdgeS001G003082F01LogY) := pow_two q11EdgeS001G003082F01LogY
  have hBridge8 : (q11EdgeS001G003082F01LogY ^ 2) = N3.frac (10554929006671410529) (18006987889356650165601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082F01LogH1 = N3.frac (1928228513970107971849380005001057378901981395274663254877072972498330227670877591633515229) (5782650963879031805212604163952834399791540234094626782839886842464410487416266692265232055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082F01LogH2 = N3.frac (64253646487693821354993411583343119791575233971139988628376676709536) (321133717610648825135481907383161492960028743376443447989535011724055) := rfl
  have hInt19 : (18006987889356650165601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (321133717610648825135481907383161492960028743376443447989535011724055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5782650963879031805212604163952834399791540234094626782839886842464410487416266692265232055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10554929006671410529 : Int) * (64253646487693821354993411583343119791575233971139988628376676709536 : Int) * (5782650963879031805212604163952834399791540234094626782839886842464410487416266692265232055 : Int) = (678192677097370111845283683445912304801317243120993930444025010193398532122027545104544 : Int) * 18006987889356650165601 * 321133717610648825135481907383161492960028743376443447989535011724055 := rfl
  have hBridge23 : ((q11EdgeS001G003082F01LogY ^ 2) * q11EdgeS001G003082F01LogH2) = N3.frac (678192677097370111845283683445912304801317243120993930444025010193398532122027545104544) (5782650963879031805212604163952834399791540234094626782839886842464410487416266692265232055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5782650963879031805212604163952834399791540234094626782839886842464410487416266692265232055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5782650963879031805212604163952834399791540234094626782839886842464410487416266692265232055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5782650963879031805212604163952834399791540234094626782839886842464410487416266692265232055 + (678192677097370111845283683445912304801317243120993930444025010193398532122027545104544 : Int) * 3) * (5782650963879031805212604163952834399791540234094626782839886842464410487416266692265232055 : Int) = (1928228513970107971849380005001057378901981395274663254877072972498330227670877591633515229 : Int) * 3 * 5782650963879031805212604163952834399791540234094626782839886842464410487416266692265232055 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G003082F01LogY ^ 2) * q11EdgeS001G003082F01LogH2)) = N3.frac (1928228513970107971849380005001057378901981395274663254877072972498330227670877591633515229) (5782650963879031805212604163952834399791540234094626782839886842464410487416266692265232055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5782650963879031805212604163952834399791540234094626782839886842464410487416266692265232055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5782650963879031805212604163952834399791540234094626782839886842464410487416266692265232055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1928228513970107971849380005001057378901981395274663254877072972498330227670877591633515229 : Int) * 5782650963879031805212604163952834399791540234094626782839886842464410487416266692265232055 = (1928228513970107971849380005001057378901981395274663254877072972498330227670877591633515229 : Int) * 5782650963879031805212604163952834399791540234094626782839886842464410487416266692265232055 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G003082F01LogY ^ 2) * q11EdgeS001G003082F01LogH2)) = q11EdgeS001G003082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082F01LogY ^ 2) 1 4 q11EdgeS001G003082F01LogH2 q11EdgeS001G003082F01LogH1 q11EdgeS001G003082F01LogH2_exact hBridge32
theorem q11EdgeS001G003082F01LogH0_exact : hsum (q11EdgeS001G003082F01LogY ^ 2) 0 6 = q11EdgeS001G003082F01LogH0 := by
  have hBridge1 : q11EdgeS001G003082F01LogY = N3.frac (-3248835023) (134190118449) := rfl
  have hInt2 : (134190118449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (134190118449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (18006987889356650165601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3248835023 : Int) * (-3248835023 : Int) * (18006987889356650165601 : Int) = (10554929006671410529 : Int) * 134190118449 * 134190118449 := rfl
  have hBridge6 : (q11EdgeS001G003082F01LogY * q11EdgeS001G003082F01LogY) = N3.frac (10554929006671410529) (18006987889356650165601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082F01LogY ^ 2) = (q11EdgeS001G003082F01LogY * q11EdgeS001G003082F01LogY) := pow_two q11EdgeS001G003082F01LogY
  have hBridge8 : (q11EdgeS001G003082F01LogY ^ 2) = N3.frac (10554929006671410529) (18006987889356650165601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082F01LogH0 = N3.frac (104148478190019879603165031619671749249281812301877336450235112255029281211263380864563161439751165150038475986196) (104128125874946285601389409213110280654355089663437151622941578346791226067862334228499976232577157413230443540055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082F01LogH1 = N3.frac (1928228513970107971849380005001057378901981395274663254877072972498330227670877591633515229) (5782650963879031805212604163952834399791540234094626782839886842464410487416266692265232055) := rfl
  have hInt19 : (18006987889356650165601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5782650963879031805212604163952834399791540234094626782839886842464410487416266692265232055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (104128125874946285601389409213110280654355089663437151622941578346791226067862334228499976232577157413230443540055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10554929006671410529 : Int) * (1928228513970107971849380005001057378901981395274663254877072972498330227670877591633515229 : Int) * (104128125874946285601389409213110280654355089663437151622941578346791226067862334228499976232577157413230443540055 : Int) = (20352315073594001775622406561468594926722638440184827293533908238055143401046636063185207174007736808032446141 : Int) * 18006987889356650165601 * 5782650963879031805212604163952834399791540234094626782839886842464410487416266692265232055 := rfl
  have hBridge23 : ((q11EdgeS001G003082F01LogY ^ 2) * q11EdgeS001G003082F01LogH1) = N3.frac (20352315073594001775622406561468594926722638440184827293533908238055143401046636063185207174007736808032446141) (104128125874946285601389409213110280654355089663437151622941578346791226067862334228499976232577157413230443540055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (104128125874946285601389409213110280654355089663437151622941578346791226067862334228499976232577157413230443540055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (104128125874946285601389409213110280654355089663437151622941578346791226067862334228499976232577157413230443540055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 104128125874946285601389409213110280654355089663437151622941578346791226067862334228499976232577157413230443540055 + (20352315073594001775622406561468594926722638440184827293533908238055143401046636063185207174007736808032446141 : Int) * 1) * (104128125874946285601389409213110280654355089663437151622941578346791226067862334228499976232577157413230443540055 : Int) = (104148478190019879603165031619671749249281812301877336450235112255029281211263380864563161439751165150038475986196 : Int) * 1 * 104128125874946285601389409213110280654355089663437151622941578346791226067862334228499976232577157413230443540055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G003082F01LogY ^ 2) * q11EdgeS001G003082F01LogH1)) = N3.frac (104148478190019879603165031619671749249281812301877336450235112255029281211263380864563161439751165150038475986196) (104128125874946285601389409213110280654355089663437151622941578346791226067862334228499976232577157413230443540055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (104128125874946285601389409213110280654355089663437151622941578346791226067862334228499976232577157413230443540055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (104128125874946285601389409213110280654355089663437151622941578346791226067862334228499976232577157413230443540055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (104148478190019879603165031619671749249281812301877336450235112255029281211263380864563161439751165150038475986196 : Int) * 104128125874946285601389409213110280654355089663437151622941578346791226067862334228499976232577157413230443540055 = (104148478190019879603165031619671749249281812301877336450235112255029281211263380864563161439751165150038475986196 : Int) * 104128125874946285601389409213110280654355089663437151622941578346791226067862334228499976232577157413230443540055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G003082F01LogY ^ 2) * q11EdgeS001G003082F01LogH1)) = q11EdgeS001G003082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082F01LogY ^ 2) 0 5 q11EdgeS001G003082F01LogH1 q11EdgeS001G003082F01LogH0 q11EdgeS001G003082F01LogH1_exact hBridge32
theorem q11EdgeS001G003082F01LogP0_exact : (q11EdgeS001G003082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G003082F01LogP0 := by
  have hBridge1 : q11EdgeS001G003082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G003082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G003082F01LogP1_exact : (q11EdgeS001G003082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G003082F01LogP1 := by
  have hBridge1 : q11EdgeS001G003082F01LogP1 = N3.frac (10554929006671410529) (18006987889356650165601) := rfl
  have hBridge2 : q11EdgeS001G003082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G003082F01LogY = N3.frac (-3248835023) (134190118449) := rfl
  have hInt4 : (134190118449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (134190118449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18006987889356650165601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3248835023 : Int) * (-3248835023 : Int) * (18006987889356650165601 : Int) = (10554929006671410529 : Int) * 134190118449 * 134190118449 := rfl
  have hBridge8 : (q11EdgeS001G003082F01LogY * q11EdgeS001G003082F01LogY) = N3.frac (10554929006671410529) (18006987889356650165601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082F01LogY ^ 2) = (q11EdgeS001G003082F01LogY * q11EdgeS001G003082F01LogY) := pow_two q11EdgeS001G003082F01LogY
  have hBridge10 : (q11EdgeS001G003082F01LogY ^ 2) = N3.frac (10554929006671410529) (18006987889356650165601) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (18006987889356650165601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (18006987889356650165601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (10554929006671410529 : Int) * (18006987889356650165601 : Int) = (10554929006671410529 : Int) * 1 * 18006987889356650165601 := rfl
  have hBridge15 : (q11EdgeS001G003082F01LogP0 * (q11EdgeS001G003082F01LogY ^ 2)) = N3.frac (10554929006671410529) (18006987889356650165601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18006987889356650165601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (18006987889356650165601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10554929006671410529 : Int) * 18006987889356650165601 = (10554929006671410529 : Int) * 18006987889356650165601 := rfl
  have hBridge19 : (q11EdgeS001G003082F01LogP0 * (q11EdgeS001G003082F01LogY ^ 2)) = q11EdgeS001G003082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082F01LogY ^ 2) 0 q11EdgeS001G003082F01LogP0 q11EdgeS001G003082F01LogP1 q11EdgeS001G003082F01LogP0_exact hBridge19
theorem q11EdgeS001G003082F01LogP2_exact : (q11EdgeS001G003082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G003082F01LogP2 := by
  have hBridge1 : q11EdgeS001G003082F01LogP2 = N3.frac (111406526335873528971402600446452059841) (324251612847437066746301302153201220723691201) := rfl
  have hBridge2 : q11EdgeS001G003082F01LogP1 = N3.frac (10554929006671410529) (18006987889356650165601) := rfl
  have hBridge3 : q11EdgeS001G003082F01LogY = N3.frac (-3248835023) (134190118449) := rfl
  have hInt4 : (134190118449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (134190118449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18006987889356650165601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3248835023 : Int) * (-3248835023 : Int) * (18006987889356650165601 : Int) = (10554929006671410529 : Int) * 134190118449 * 134190118449 := rfl
  have hBridge8 : (q11EdgeS001G003082F01LogY * q11EdgeS001G003082F01LogY) = N3.frac (10554929006671410529) (18006987889356650165601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082F01LogY ^ 2) = (q11EdgeS001G003082F01LogY * q11EdgeS001G003082F01LogY) := pow_two q11EdgeS001G003082F01LogY
  have hBridge10 : (q11EdgeS001G003082F01LogY ^ 2) = N3.frac (10554929006671410529) (18006987889356650165601) := hBridge9.trans hBridge8
  have hInt11 : (18006987889356650165601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (18006987889356650165601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (324251612847437066746301302153201220723691201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10554929006671410529 : Int) * (10554929006671410529 : Int) * (324251612847437066746301302153201220723691201 : Int) = (111406526335873528971402600446452059841 : Int) * 18006987889356650165601 * 18006987889356650165601 := rfl
  have hBridge15 : (q11EdgeS001G003082F01LogP1 * (q11EdgeS001G003082F01LogY ^ 2)) = N3.frac (111406526335873528971402600446452059841) (324251612847437066746301302153201220723691201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (324251612847437066746301302153201220723691201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (324251612847437066746301302153201220723691201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (111406526335873528971402600446452059841 : Int) * 324251612847437066746301302153201220723691201 = (111406526335873528971402600446452059841 : Int) * 324251612847437066746301302153201220723691201 := rfl
  have hBridge19 : (q11EdgeS001G003082F01LogP1 * (q11EdgeS001G003082F01LogY ^ 2)) = q11EdgeS001G003082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082F01LogY ^ 2) 1 q11EdgeS001G003082F01LogP1 q11EdgeS001G003082F01LogP2 q11EdgeS001G003082F01LogP1_exact hBridge19
theorem q11EdgeS001G003082F01LogP3_exact : (q11EdgeS001G003082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G003082F01LogP3 := by
  have hBridge1 : q11EdgeS001G003082F01LogP3 = N3.frac (1175887976355013924069059929719871642041946661716985465889) (5838794865648160457008761952421118053818704425026244508900636576801) := rfl
  have hBridge2 : q11EdgeS001G003082F01LogP2 = N3.frac (111406526335873528971402600446452059841) (324251612847437066746301302153201220723691201) := rfl
  have hBridge3 : q11EdgeS001G003082F01LogY = N3.frac (-3248835023) (134190118449) := rfl
  have hInt4 : (134190118449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (134190118449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18006987889356650165601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3248835023 : Int) * (-3248835023 : Int) * (18006987889356650165601 : Int) = (10554929006671410529 : Int) * 134190118449 * 134190118449 := rfl
  have hBridge8 : (q11EdgeS001G003082F01LogY * q11EdgeS001G003082F01LogY) = N3.frac (10554929006671410529) (18006987889356650165601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082F01LogY ^ 2) = (q11EdgeS001G003082F01LogY * q11EdgeS001G003082F01LogY) := pow_two q11EdgeS001G003082F01LogY
  have hBridge10 : (q11EdgeS001G003082F01LogY ^ 2) = N3.frac (10554929006671410529) (18006987889356650165601) := hBridge9.trans hBridge8
  have hInt11 : (324251612847437066746301302153201220723691201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (18006987889356650165601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5838794865648160457008761952421118053818704425026244508900636576801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (111406526335873528971402600446452059841 : Int) * (10554929006671410529 : Int) * (5838794865648160457008761952421118053818704425026244508900636576801 : Int) = (1175887976355013924069059929719871642041946661716985465889 : Int) * 324251612847437066746301302153201220723691201 * 18006987889356650165601 := rfl
  have hBridge15 : (q11EdgeS001G003082F01LogP2 * (q11EdgeS001G003082F01LogY ^ 2)) = N3.frac (1175887976355013924069059929719871642041946661716985465889) (5838794865648160457008761952421118053818704425026244508900636576801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5838794865648160457008761952421118053818704425026244508900636576801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5838794865648160457008761952421118053818704425026244508900636576801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1175887976355013924069059929719871642041946661716985465889 : Int) * 5838794865648160457008761952421118053818704425026244508900636576801 = (1175887976355013924069059929719871642041946661716985465889 : Int) * 5838794865648160457008761952421118053818704425026244508900636576801 := rfl
  have hBridge19 : (q11EdgeS001G003082F01LogP2 * (q11EdgeS001G003082F01LogY ^ 2)) = q11EdgeS001G003082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082F01LogY ^ 2) 2 q11EdgeS001G003082F01LogP2 q11EdgeS001G003082F01LogP3 q11EdgeS001G003082F01LogP2_exact hBridge19
theorem q11EdgeS001G003082F01LogP4_exact : (q11EdgeS001G003082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G003082F01LogP4 := by
  have hBridge1 : q11EdgeS001G003082F01LogP4 = N3.frac (12411414110225682188939661589914168009131313729456961705125414936271844945281) (105139108434164214640229166617324261814391640619902305142543397135716554316659394404822401) := rfl
  have hBridge2 : q11EdgeS001G003082F01LogP3 = N3.frac (1175887976355013924069059929719871642041946661716985465889) (5838794865648160457008761952421118053818704425026244508900636576801) := rfl
  have hBridge3 : q11EdgeS001G003082F01LogY = N3.frac (-3248835023) (134190118449) := rfl
  have hInt4 : (134190118449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (134190118449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18006987889356650165601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3248835023 : Int) * (-3248835023 : Int) * (18006987889356650165601 : Int) = (10554929006671410529 : Int) * 134190118449 * 134190118449 := rfl
  have hBridge8 : (q11EdgeS001G003082F01LogY * q11EdgeS001G003082F01LogY) = N3.frac (10554929006671410529) (18006987889356650165601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082F01LogY ^ 2) = (q11EdgeS001G003082F01LogY * q11EdgeS001G003082F01LogY) := pow_two q11EdgeS001G003082F01LogY
  have hBridge10 : (q11EdgeS001G003082F01LogY ^ 2) = N3.frac (10554929006671410529) (18006987889356650165601) := hBridge9.trans hBridge8
  have hInt11 : (5838794865648160457008761952421118053818704425026244508900636576801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (18006987889356650165601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (105139108434164214640229166617324261814391640619902305142543397135716554316659394404822401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1175887976355013924069059929719871642041946661716985465889 : Int) * (10554929006671410529 : Int) * (105139108434164214640229166617324261814391640619902305142543397135716554316659394404822401 : Int) = (12411414110225682188939661589914168009131313729456961705125414936271844945281 : Int) * 5838794865648160457008761952421118053818704425026244508900636576801 * 18006987889356650165601 := rfl
  have hBridge15 : (q11EdgeS001G003082F01LogP3 * (q11EdgeS001G003082F01LogY ^ 2)) = N3.frac (12411414110225682188939661589914168009131313729456961705125414936271844945281) (105139108434164214640229166617324261814391640619902305142543397135716554316659394404822401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (105139108434164214640229166617324261814391640619902305142543397135716554316659394404822401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (105139108434164214640229166617324261814391640619902305142543397135716554316659394404822401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12411414110225682188939661589914168009131313729456961705125414936271844945281 : Int) * 105139108434164214640229166617324261814391640619902305142543397135716554316659394404822401 = (12411414110225682188939661589914168009131313729456961705125414936271844945281 : Int) * 105139108434164214640229166617324261814391640619902305142543397135716554316659394404822401 := rfl
  have hBridge19 : (q11EdgeS001G003082F01LogP3 * (q11EdgeS001G003082F01LogY ^ 2)) = q11EdgeS001G003082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082F01LogY ^ 2) 3 q11EdgeS001G003082F01LogP3 q11EdgeS001G003082F01LogP4 q11EdgeS001G003082F01LogP3_exact hBridge19
theorem q11EdgeS001G003082F01LogP5_exact : (q11EdgeS001G003082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G003082F01LogP5 := by
  have hBridge1 : q11EdgeS001G003082F01LogP5 = N3.frac (131001594805831888255561496087070985107102628753537053911619122519812334567787690423203092263649) (1893238652271750647297989258420186920988274357517039120417119606305295019415678804154545022410493771149644428001) := rfl
  have hBridge2 : q11EdgeS001G003082F01LogP4 = N3.frac (12411414110225682188939661589914168009131313729456961705125414936271844945281) (105139108434164214640229166617324261814391640619902305142543397135716554316659394404822401) := rfl
  have hBridge3 : q11EdgeS001G003082F01LogY = N3.frac (-3248835023) (134190118449) := rfl
  have hInt4 : (134190118449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (134190118449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18006987889356650165601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3248835023 : Int) * (-3248835023 : Int) * (18006987889356650165601 : Int) = (10554929006671410529 : Int) * 134190118449 * 134190118449 := rfl
  have hBridge8 : (q11EdgeS001G003082F01LogY * q11EdgeS001G003082F01LogY) = N3.frac (10554929006671410529) (18006987889356650165601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082F01LogY ^ 2) = (q11EdgeS001G003082F01LogY * q11EdgeS001G003082F01LogY) := pow_two q11EdgeS001G003082F01LogY
  have hBridge10 : (q11EdgeS001G003082F01LogY ^ 2) = N3.frac (10554929006671410529) (18006987889356650165601) := hBridge9.trans hBridge8
  have hInt11 : (105139108434164214640229166617324261814391640619902305142543397135716554316659394404822401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (18006987889356650165601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1893238652271750647297989258420186920988274357517039120417119606305295019415678804154545022410493771149644428001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12411414110225682188939661589914168009131313729456961705125414936271844945281 : Int) * (10554929006671410529 : Int) * (1893238652271750647297989258420186920988274357517039120417119606305295019415678804154545022410493771149644428001 : Int) = (131001594805831888255561496087070985107102628753537053911619122519812334567787690423203092263649 : Int) * 105139108434164214640229166617324261814391640619902305142543397135716554316659394404822401 * 18006987889356650165601 := rfl
  have hBridge15 : (q11EdgeS001G003082F01LogP4 * (q11EdgeS001G003082F01LogY ^ 2)) = N3.frac (131001594805831888255561496087070985107102628753537053911619122519812334567787690423203092263649) (1893238652271750647297989258420186920988274357517039120417119606305295019415678804154545022410493771149644428001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1893238652271750647297989258420186920988274357517039120417119606305295019415678804154545022410493771149644428001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1893238652271750647297989258420186920988274357517039120417119606305295019415678804154545022410493771149644428001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (131001594805831888255561496087070985107102628753537053911619122519812334567787690423203092263649 : Int) * 1893238652271750647297989258420186920988274357517039120417119606305295019415678804154545022410493771149644428001 = (131001594805831888255561496087070985107102628753537053911619122519812334567787690423203092263649 : Int) * 1893238652271750647297989258420186920988274357517039120417119606305295019415678804154545022410493771149644428001 := rfl
  have hBridge19 : (q11EdgeS001G003082F01LogP4 * (q11EdgeS001G003082F01LogY ^ 2)) = q11EdgeS001G003082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082F01LogY ^ 2) 4 q11EdgeS001G003082F01LogP4 q11EdgeS001G003082F01LogP5 q11EdgeS001G003082F01LogP4_exact hBridge19
theorem q11EdgeS001G003082F01LogP6_exact : (q11EdgeS001G003082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G003082F01LogP6 := by
  have hBridge1 : q11EdgeS001G003082F01LogP6 = N3.frac (1382712532936289785376804016244916473567803313020868773056237360696536734103661779430498053549214051554066382560321) (34091525483119320121577737073637403971561935115830421904677959260479856538974355475562657458608539052641097681351039161287823571393601) := rfl
  have hBridge2 : q11EdgeS001G003082F01LogP5 = N3.frac (131001594805831888255561496087070985107102628753537053911619122519812334567787690423203092263649) (1893238652271750647297989258420186920988274357517039120417119606305295019415678804154545022410493771149644428001) := rfl
  have hBridge3 : q11EdgeS001G003082F01LogY = N3.frac (-3248835023) (134190118449) := rfl
  have hInt4 : (134190118449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (134190118449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18006987889356650165601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3248835023 : Int) * (-3248835023 : Int) * (18006987889356650165601 : Int) = (10554929006671410529 : Int) * 134190118449 * 134190118449 := rfl
  have hBridge8 : (q11EdgeS001G003082F01LogY * q11EdgeS001G003082F01LogY) = N3.frac (10554929006671410529) (18006987889356650165601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082F01LogY ^ 2) = (q11EdgeS001G003082F01LogY * q11EdgeS001G003082F01LogY) := pow_two q11EdgeS001G003082F01LogY
  have hBridge10 : (q11EdgeS001G003082F01LogY ^ 2) = N3.frac (10554929006671410529) (18006987889356650165601) := hBridge9.trans hBridge8
  have hInt11 : (1893238652271750647297989258420186920988274357517039120417119606305295019415678804154545022410493771149644428001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (18006987889356650165601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (34091525483119320121577737073637403971561935115830421904677959260479856538974355475562657458608539052641097681351039161287823571393601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (131001594805831888255561496087070985107102628753537053911619122519812334567787690423203092263649 : Int) * (10554929006671410529 : Int) * (34091525483119320121577737073637403971561935115830421904677959260479856538974355475562657458608539052641097681351039161287823571393601 : Int) = (1382712532936289785376804016244916473567803313020868773056237360696536734103661779430498053549214051554066382560321 : Int) * 1893238652271750647297989258420186920988274357517039120417119606305295019415678804154545022410493771149644428001 * 18006987889356650165601 := rfl
  have hBridge15 : (q11EdgeS001G003082F01LogP5 * (q11EdgeS001G003082F01LogY ^ 2)) = N3.frac (1382712532936289785376804016244916473567803313020868773056237360696536734103661779430498053549214051554066382560321) (34091525483119320121577737073637403971561935115830421904677959260479856538974355475562657458608539052641097681351039161287823571393601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (34091525483119320121577737073637403971561935115830421904677959260479856538974355475562657458608539052641097681351039161287823571393601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (34091525483119320121577737073637403971561935115830421904677959260479856538974355475562657458608539052641097681351039161287823571393601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1382712532936289785376804016244916473567803313020868773056237360696536734103661779430498053549214051554066382560321 : Int) * 34091525483119320121577737073637403971561935115830421904677959260479856538974355475562657458608539052641097681351039161287823571393601 = (1382712532936289785376804016244916473567803313020868773056237360696536734103661779430498053549214051554066382560321 : Int) * 34091525483119320121577737073637403971561935115830421904677959260479856538974355475562657458608539052641097681351039161287823571393601 := rfl
  have hBridge19 : (q11EdgeS001G003082F01LogP5 * (q11EdgeS001G003082F01LogY ^ 2)) = q11EdgeS001G003082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082F01LogY ^ 2) 5 q11EdgeS001G003082F01LogP5 q11EdgeS001G003082F01LogP6 q11EdgeS001G003082F01LogP5_exact hBridge19
def q11EdgeS001G003082F01LogPositive : QI := ⟨((1497621634165 : Rat) / 549755813888), ((748810817083 : Rat) / 274877906944)⟩
theorem q11EdgeS001G003082F01LogPositive_exact : logPos q11EdgeS001G003082F01LogArgument q11EdgeS001G003082F01LogK = q11EdgeS001G003082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G003082F01LogArgument q11EdgeS001G003082F01LogK q11EdgeS001G003082F01LogDown q11EdgeS001G003082F01LogUp q11EdgeS001G003082F01LogY q11EdgeS001G003082F01LogH0 q11EdgeS001G003082F01LogP6 q11EdgeS001G003082F01LogPositive
    q11EdgeS001G003082F01LogDown_exact q11EdgeS001G003082F01LogUp_exact q11EdgeS001G003082F01LogY_exact q11EdgeS001G003082F01LogH0_exact q11EdgeS001G003082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082F01LogDown = N3.frac (65470641713) (68719476736) := rfl
  have hBridge5 : q11EdgeS001G003082F01LogUp = N3.frac (1047530267409) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G003082F01LogY = N3.frac (-3248835023) (134190118449) := rfl
  have hBridge7 : q11EdgeS001G003082F01LogH0 = N3.frac (104148478190019879603165031619671749249281812301877336450235112255029281211263380864563161439751165150038475986196) (104128125874946285601389409213110280654355089663437151622941578346791226067862334228499976232577157413230443540055) := rfl
  have hBridge8 : q11EdgeS001G003082F01LogP6 = N3.frac (1382712532936289785376804016244916473567803313020868773056237360696536734103661779430498053549214051554066382560321) (34091525483119320121577737073637403971561935115830421904677959260479856538974355475562657458608539052641097681351039161287823571393601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (65470641713 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65470641712 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G003082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (134190118449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 134190118448 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-3248835023 : Int) * 1 < (0 : Int) * 134190118449 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3248835022 rfl
  have hBridge16 : q11EdgeS001G003082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G003082F01LogY) = N3.frac (3248835023) (134190118449) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-3248835023) (134190118449))
  have hInt18 : (134190118449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (104128125874946285601389409213110280654355089663437151622941578346791226067862334228499976232577157413230443540055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13972965545031423826363028021281400444707542709642646920749702984162928225120383142348038842243213525813111658372787325974695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-3248835023 : Int) * (104148478190019879603165031619671749249281812301877336450235112255029281211263380864563161439751165150038475986196 : Int) * (13972965545031423826363028021281400444707542709642646920749702984162928225120383142348038842243213525813111658372787325974695 : Int) = (-338361223535888233921005896374891994724740709403251339309478329278475636689668333830180818481066689744502050581498029342508 : Int) * 134190118449 * 104128125874946285601389409213110280654355089663437151622941578346791226067862334228499976232577157413230443540055 := rfl
  have hBridge22 : (q11EdgeS001G003082F01LogY * q11EdgeS001G003082F01LogH0) = N3.frac (-338361223535888233921005896374891994724740709403251339309478329278475636689668333830180818481066689744502050581498029342508) (13972965545031423826363028021281400444707542709642646920749702984162928225120383142348038842243213525813111658372787325974695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (13972965545031423826363028021281400444707542709642646920749702984162928225120383142348038842243213525813111658372787325974695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13972965545031423826363028021281400444707542709642646920749702984162928225120383142348038842243213525813111658372787325974695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-338361223535888233921005896374891994724740709403251339309478329278475636689668333830180818481066689744502050581498029342508 : Int) * (13972965545031423826363028021281400444707542709642646920749702984162928225120383142348038842243213525813111658372787325974695 : Int) = (-676722447071776467842011792749783989449481418806502678618956658556951273379336667660361636962133379489004101162996058685016 : Int) * 1 * 13972965545031423826363028021281400444707542709642646920749702984162928225120383142348038842243213525813111658372787325974695 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G003082F01LogY * q11EdgeS001G003082F01LogH0)) = N3.frac (-676722447071776467842011792749783989449481418806502678618956658556951273379336667660361636962133379489004101162996058685016) (13972965545031423826363028021281400444707542709642646920749702984162928225120383142348038842243213525813111658372787325974695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (134190118449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (34091525483119320121577737073637403971561935115830421904677959260479856538974355475562657458608539052641097681351039161287823571393601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4574745842686883517114865618672781874220759100732936850386379540363388393543495946239184729291893170196751144145875203402450660426721526190644849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3248835023 : Int) * (1382712532936289785376804016244916473567803313020868773056237360696536734103661779430498053549214051554066382560321 : Int) * (4574745842686883517114865618672781874220759100732936850386379540363388393543495946239184729291893170196751144145875203402450660426721526190644849 : Int) = (4492204903744459282409314139783545585036733168517630399792142686031992216562014901560303070704016064812578441728887274922383 : Int) * 134190118449 * 34091525483119320121577737073637403971561935115830421904677959260479856538974355475562657458608539052641097681351039161287823571393601 := rfl
  have hBridge32 : ((-q11EdgeS001G003082F01LogY) * q11EdgeS001G003082F01LogP6) = N3.frac (4492204903744459282409314139783545585036733168517630399792142686031992216562014901560303070704016064812578441728887274922383) (4574745842686883517114865618672781874220759100732936850386379540363388393543495946239184729291893170196751144145875203402450660426721526190644849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (134190118449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (134190118449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (18006987889356650165601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-3248835023 : Int) * (-3248835023 : Int) * (18006987889356650165601 : Int) = (10554929006671410529 : Int) * 134190118449 * 134190118449 := rfl
  have hBridge37 : (q11EdgeS001G003082F01LogY * q11EdgeS001G003082F01LogY) = N3.frac (10554929006671410529) (18006987889356650165601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G003082F01LogY ^ 2) = (q11EdgeS001G003082F01LogY * q11EdgeS001G003082F01LogY) := pow_two q11EdgeS001G003082F01LogY
  have hBridge39 : (q11EdgeS001G003082F01LogY ^ 2) = N3.frac (10554929006671410529) (18006987889356650165601) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (18006987889356650165601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (18006987889356650165601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 18006987889356650165601 - (10554929006671410529 : Int) * 1) * (18006987889356650165601 : Int) = (17996432960349978755072 : Int) * 1 * 18006987889356650165601 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G003082F01LogY ^ 2)) = N3.frac (17996432960349978755072) (18006987889356650165601) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4574745842686883517114865618672781874220759100732936850386379540363388393543495946239184729291893170196751144145875203402450660426721526190644849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (18006987889356650165601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4572064321607965837647326583153860138881996276913601706088572106067689360290579420054951641116302367803815882227364260999510958137717156455907328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (17996432960349978755072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (4492204903744459282409314139783545585036733168517630399792142686031992216562014901560303070704016064812578441728887274922383 : Int) * 18006987889356650165601 * (4572064321607965837647326583153860138881996276913601706088572106067689360290579420054951641116302367803815882227364260999510958137717156455907328 : Int) = (4492204903744459282409314139783545585036733168517630399792142686031992216562014901560303070704016064812578441728887274922383 : Int) * 4574745842686883517114865618672781874220759100732936850386379540363388393543495946239184729291893170196751144145875203402450660426721526190644849 * (17996432960349978755072 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G003082F01LogY) * q11EdgeS001G003082F01LogP6) / ((1 : Rat) - (q11EdgeS001G003082F01LogY ^ 2))) = N3.frac (4492204903744459282409314139783545585036733168517630399792142686031992216562014901560303070704016064812578441728887274922383) (4572064321607965837647326583153860138881996276913601706088572106067689360290579420054951641116302367803815882227364260999510958137717156455907328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4572064321607965837647326583153860138881996276913601706088572106067689360290579420054951641116302367803815882227364260999510958137717156455907328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2286032160803982918823663291576930069440998138456800853044286053033844680145289710027475820558151183901907941113682130499755479068858578227953664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (4492204903744459282409314139783545585036733168517630399792142686031992216562014901560303070704016064812578441728887274922383 : Int) * (2286032160803982918823663291576930069440998138456800853044286053033844680145289710027475820558151183901907941113682130499755479068858578227953664 : Int) = (4492204903744459282409314139783545585036733168517630399792142686031992216562014901560303070704016064812578441728887274922383 : Int) * 1 * 4572064321607965837647326583153860138881996276913601706088572106067689360290579420054951641116302367803815882227364260999510958137717156455907328 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G003082F01LogY) * q11EdgeS001G003082F01LogP6) / ((1 : Rat) - (q11EdgeS001G003082F01LogY ^ 2)))) = N3.frac (4492204903744459282409314139783545585036733168517630399792142686031992216562014901560303070704016064812578441728887274922383) (2286032160803982918823663291576930069440998138456800853044286053033844680145289710027475820558151183901907941113682130499755479068858578227953664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS001G003082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS001G003082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G003082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G003082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1047530267409 : Int) * 68719476736 - (65470641713 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge71 : (q11EdgeS001G003082F01LogUp - q11EdgeS001G003082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1047530267408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (65470641713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 68719476736 * (1047530267408 : Int) = (1 : Int) * 1099511627776 * (65470641713 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G003082F01LogUp - q11EdgeS001G003082F01LogDown) / q11EdgeS001G003082F01LogDown) = N3.frac (1) (1047530267408) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (13972965545031423826363028021281400444707542709642646920749702984162928225120383142348038842243213525813111658372787325974695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2286032160803982918823663291576930069440998138456800853044286053033844680145289710027475820558151183901907941113682130499755479068858578227953664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (125731768844219060535301481036731153819254897615124046917435732916861457407990934051511170130698315114604936761252517177486551348787221802537451520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-676722447071776467842011792749783989449481418806502678618956658556951273379336667660361636962133379489004101162996058685016 : Int) * 2286032160803982918823663291576930069440998138456800853044286053033844680145289710027475820558151183901907941113682130499755479068858578227953664 - (4492204903744459282409314139783545585036733168517630399792142686031992216562014901560303070704016064812578441728887274922383 : Int) * 13972965545031423826363028021281400444707542709642646920749702984162928225120383142348038842243213525813111658372787325974695) * (125731768844219060535301481036731153819254897615124046917435732916861457407990934051511170130698315114604936761252517177486551348787221802537451520 : Int) = (-6089295075745605995836980689602802435640238245958772885885207797462009520478143733476041387061823715174525080840568082418313768544881076650931641 : Int) * 13972965545031423826363028021281400444707542709642646920749702984162928225120383142348038842243213525813111658372787325974695 * 2286032160803982918823663291576930069440998138456800853044286053033844680145289710027475820558151183901907941113682130499755479068858578227953664 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G003082F01LogY * q11EdgeS001G003082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G003082F01LogY) * q11EdgeS001G003082F01LogP6) / ((1 : Rat) - (q11EdgeS001G003082F01LogY ^ 2))))) = N3.frac (-6089295075745605995836980689602802435640238245958772885885207797462009520478143733476041387061823715174525080840568082418313768544881076650931641) (125731768844219060535301481036731153819254897615124046917435732916861457407990934051511170130698315114604936761252517177486551348787221802537451520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G003082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (125731768844219060535301481036731153819254897615124046917435732916861457407990934051511170130698315114604936761252517177486551348787221802537451520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (11990715870305925420313022712395778066564073335182575885528157512365480175780385403777234089917975913486951519131900518177657256010744266752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-6089295075745605995836980689602802435640238245958772885885207797462009520478143733476041387061823715174525080840568082418313768544881076650931641 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 125731768844219060535301481036731153819254897615124046917435732916861457407990934051511170130698315114604936761252517177486551348787221802537451520) * (11990715870305925420313022712395778066564073335182575885528157512365480175780385403777234089917975913486951519131900518177657256010744266752000000000000000000000 : Int) = (32664603161716008690779582664948050128762621417689655375301459878239047162347278661667244851544409255566312350104676307436768608329259279118933889443342348898711 : Int) * 125731768844219060535301481036731153819254897615124046917435732916861457407990934051511170130698315114604936761252517177486551348787221802537451520 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G003082F01LogY * q11EdgeS001G003082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G003082F01LogY) * q11EdgeS001G003082F01LogP6) / ((1 : Rat) - (q11EdgeS001G003082F01LogY ^ 2))))) + ((q11EdgeS001G003082F01LogK : Rat) * L2.lo)) = N3.frac (32664603161716008690779582664948050128762621417689655375301459878239047162347278661667244851544409255566312350104676307436768608329259279118933889443342348898711) (11990715870305925420313022712395778066564073335182575885528157512365480175780385403777234089917975913486951519131900518177657256010744266752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (13972965545031423826363028021281400444707542709642646920749702984162928225120383142348038842243213525813111658372787325974695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2286032160803982918823663291576930069440998138456800853044286053033844680145289710027475820558151183901907941113682130499755479068858578227953664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (41910589614739686845100493678910384606418299205041348972478577638953819135996978017170390043566105038201645587084172392495517116262407267512483840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-676722447071776467842011792749783989449481418806502678618956658556951273379336667660361636962133379489004101162996058685016 : Int) * 2286032160803982918823663291576930069440998138456800853044286053033844680145289710027475820558151183901907941113682130499755479068858578227953664 + (4492204903744459282409314139783545585036733168517630399792142686031992216562014901560303070704016064812578441728887274922383 : Int) * 13972965545031423826363028021281400444707542709642646920749702984162928225120383142348038842243213525813111658372787325974695) * (41910589614739686845100493678910384606418299205041348972478577638953819135996978017170390043566105038201645587084172392495517116262407267512483840 : Int) = (-2029765025248535331780946050063637304858404563527527623843722382975023392167002679337507414413334025334297247687708771762976713318234492136489837 : Int) * 13972965545031423826363028021281400444707542709642646920749702984162928225120383142348038842243213525813111658372787325974695 * 2286032160803982918823663291576930069440998138456800853044286053033844680145289710027475820558151183901907941113682130499755479068858578227953664 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G003082F01LogY * q11EdgeS001G003082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G003082F01LogY) * q11EdgeS001G003082F01LogP6) / ((1 : Rat) - (q11EdgeS001G003082F01LogY ^ 2))))) = N3.frac (-2029765025248535331780946050063637304858404563527527623843722382975023392167002679337507414413334025334297247687708771762976713318234492136489837) (41910589614739686845100493678910384606418299205041348972478577638953819135996978017170390043566105038201645587084172392495517116262407267512483840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (41910589614739686845100493678910384606418299205041348972478577638953819135996978017170390043566105038201645587084172392495517116262407267512483840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1047530267408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (41910589614739686845100493678910384606418299205041348972478577638953819135996978017170390043566105038201645587084172392495517116262407267512483840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2029765025248535331780946050063637304858404563527527623843722382975023392167002679337507414413334025334297247687708771762976713318234492136489837 : Int) * 1047530267408 + (1 : Int) * 41910589614739686845100493678910384606418299205041348972478577638953819135996978017170390043566105038201645587084172392495517116262407267512483840) * (41910589614739686845100493678910384606418299205041348972478577638953819135996978017170390043566105038201645587084172392495517116262407267512483840 : Int) = (-2029765025208526378418249529645941046208447758912128455695430121394026673421207090895849166907084332349515710773500660842505082557284754570773357 : Int) * 41910589614739686845100493678910384606418299205041348972478577638953819135996978017170390043566105038201645587084172392495517116262407267512483840 * 1047530267408 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G003082F01LogY * q11EdgeS001G003082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G003082F01LogY) * q11EdgeS001G003082F01LogP6) / ((1 : Rat) - (q11EdgeS001G003082F01LogY ^ 2))))) + ((q11EdgeS001G003082F01LogUp - q11EdgeS001G003082F01LogDown) / q11EdgeS001G003082F01LogDown)) = N3.frac (-2029765025208526378418249529645941046208447758912128455695430121394026673421207090895849166907084332349515710773500660842505082557284754570773357) (41910589614739686845100493678910384606418299205041348972478577638953819135996978017170390043566105038201645587084172392495517116262407267512483840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G003082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (41910589614739686845100493678910384606418299205041348972478577638953819135996978017170390043566105038201645587084172392495517116262407267512483840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (3996905290101975140104340904131926022188024445060858628509385837455160058593461801259078029972658637828983839710633506059219085336914755584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2029765025208526378418249529645941046208447758912128455695430121394026673421207090895849166907084332349515710773500660842505082557284754570773357 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 41910589614739686845100493678910384606418299205041348972478577638953819135996978017170390043566105038201645587084172392495517116262407267512483840) * (3996905290101975140104340904131926022188024445060858628509385837455160058593461801259078029972658637828983839710633506059219085336914755584000000000000000000000 : Int) = (10888201053909151781416386791891972912385624124212989580860041712334451575626973027922944039996555304526616351358937263419386198374196709323333422214653344332323 : Int) * 41910589614739686845100493678910384606418299205041348972478577638953819135996978017170390043566105038201645587084172392495517116262407267512483840 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G003082F01LogY * q11EdgeS001G003082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G003082F01LogY) * q11EdgeS001G003082F01LogP6) / ((1 : Rat) - (q11EdgeS001G003082F01LogY ^ 2))))) + ((q11EdgeS001G003082F01LogUp - q11EdgeS001G003082F01LogDown) / q11EdgeS001G003082F01LogDown)) + ((q11EdgeS001G003082F01LogK : Rat) * L2.hi)) = N3.frac (10888201053909151781416386791891972912385624124212989580860041712334451575626973027922944039996555304526616351358937263419386198374196709323333422214653344332323) (3996905290101975140104340904131926022188024445060858628509385837455160058593461801259078029972658637828983839710633506059219085336914755584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (11990715870305925420313022712395778066564073335182575885528157512365480175780385403777234089917975913486951519131900518177657256010744266752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2995243268330 : Int) * 11990715870305925420313022712395778066564073335182575885528157512365480175780385403777234089917975913486951519131900518177657256010744266752000000000000000000000 ≤ (32664603161716008690779582664948050128762621417689655375301459878239047162347278661667244851544409255566312350104676307436768608329259279118933889443342348898711 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3924428133214457625130714964332961838731610256573881851146274741425613176873798049337611409162485800352418348515771661400866610341494319420168563657052558196736 rfl
  have hInt115 : (32664603161716008690779582664948050128762621417689655375301459878239047162347278661667244851544409255566312350104676307436768608329259279118933889443342348898711 : Int) * 1099511627776 < ((2995243268330 : Int)+1) * 11990715870305925420313022712395778066564073335182575885528157512365480175780385403777234089917975913486951519131900518177657256010744266752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8066287737091467795182307748062816227832463078608694034381882770939866998906587354439622680755490113134533170616128856776790645669249947331831436342947441803263 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G003082F01LogY * q11EdgeS001G003082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G003082F01LogY) * q11EdgeS001G003082F01LogP6) / ((1 : Rat) - (q11EdgeS001G003082F01LogY ^ 2))))) + ((q11EdgeS001G003082F01LogK : Rat) * L2.lo))) = N3.frac (2995243268330) 1099511627776 := root129_rdn_cert (2995243268330 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (3996905290101975140104340904131926022188024445060858628509385837455160058593461801259078029972658637828983839710633506059219085336914755584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2995243268332 : Int)-1) * 3996905290101975140104340904131926022188024445060858628509385837455160058593461801259078029972658637828983839710633506059219085336914755584000000000000000000000 < (10888201053909151781416386791891972912385624124212989580860041712334451575626973027922944039996555304526616351358937263419386198374196709323333422214653344332323 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1506480283943906340848054544850649602909840317157426675394059279651093272360452335707335372603335304663332164379353531088517825160853947314177506394685621403647 rfl
  have hInt119 : (10888201053909151781416386791891972912385624124212989580860041712334451575626973027922944039996555304526616351358937263419386198374196709323333422214653344332323 : Int) * 1099511627776 ≤ (2995243268332 : Int) * 3996905290101975140104340904131926022188024445060858628509385837455160058593461801259078029972658637828983839710633506059219085336914755584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2490425006158068799256286359281276419278184127903431953115326557804066786233009465551742657369323333165651675331279974970701260176060808269822493605314378596352 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G003082F01LogY * q11EdgeS001G003082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G003082F01LogY) * q11EdgeS001G003082F01LogP6) / ((1 : Rat) - (q11EdgeS001G003082F01LogY ^ 2))))) + ((q11EdgeS001G003082F01LogUp - q11EdgeS001G003082F01LogDown) / q11EdgeS001G003082F01LogDown)) + ((q11EdgeS001G003082F01LogK : Rat) * L2.hi))) = N3.frac (2995243268332) 1099511627776 := root129_rup_cert (2995243268332 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G003082F01LogPositive.lo = N3.frac (1497621634165) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G003082F01LogPositive.hi = N3.frac (748810817083) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2995243268330 : Int) * 549755813888 = (1497621634165 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G003082F01LogY * q11EdgeS001G003082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G003082F01LogY) * q11EdgeS001G003082F01LogP6) / ((1 : Rat) - (q11EdgeS001G003082F01LogY ^ 2))))) + ((q11EdgeS001G003082F01LogK : Rat) * L2.lo))) = q11EdgeS001G003082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2995243268332 : Int) * 274877906944 = (748810817083 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G003082F01LogY * q11EdgeS001G003082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G003082F01LogY) * q11EdgeS001G003082F01LogP6) / ((1 : Rat) - (q11EdgeS001G003082F01LogY ^ 2))))) + ((q11EdgeS001G003082F01LogUp - q11EdgeS001G003082F01LogDown) / q11EdgeS001G003082F01LogDown)) + ((q11EdgeS001G003082F01LogK : Rat) * L2.hi))) = q11EdgeS001G003082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G003082F01LogValue : QI := ⟨((1497621634165 : Rat) / 549755813888), ((748810817083 : Rat) / 274877906944)⟩
theorem q11EdgeS001G003082F01LogValue_exact : logI q11EdgeS001G003082F01LogArgument = q11EdgeS001G003082F01LogValue := by
  refine q11LogI082_exact q11EdgeS001G003082F01LogArgument q11EdgeS001G003082F01LogK q11EdgeS001G003082F01LogPositive q11EdgeS001G003082F01LogValue q11EdgeS001G003082F01LogK_exact q11EdgeS001G003082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082F01LogArgument = N3.frac (1491948525183421616281911329764300411705721) (97873947090131540135292816171918025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97873947090131540135292816171918025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97873947090131540135292816171918024999999 rfl
  have hInt7 : (0 : Int) * 97873947090131540135292816171918025000000 < (1491948525183421616281911329764300411705721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1491948525183421616281911329764300411705720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G003082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G003082F01LogPositive.lo = N3.frac (1497621634165) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G003082F01LogPositive.hi = N3.frac (748810817083) (274877906944) := rfl
  have hBridge11 : q11EdgeS001G003082F01LogValue.lo = N3.frac (1497621634165) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G003082F01LogValue.hi = N3.frac (748810817083) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1497621634165 : Int) * 549755813888 = (1497621634165 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G003082F01LogPositive.lo = q11EdgeS001G003082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (748810817083 : Int) * 274877906944 = (748810817083 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS001G003082F01LogPositive.hi = q11EdgeS001G003082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G003082F01AtanMagnitude : Rat := ((1221219894323151891061 : Rat) / 23885034912500000000)
def q11EdgeS001G003082F01AtanReduced : Rat := ((23885034912500000000 : Rat) / 1221219894323151891061)
def q11EdgeS001G003082F01AtanRatio : Rat := ((23885034912500000000 : Rat) / 1221219894323151891061)
def q11EdgeS001G003082F01AtanDown : Rat := ((10752311577 : Rat) / 549755813888)
def q11EdgeS001G003082F01AtanUp : Rat := ((21504623155 : Rat) / 1099511627776)
def q11EdgeS001G003082F01AtanIndex : Nat := 0
theorem q11EdgeS001G003082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G003082F01AtanArgument = q11EdgeS001G003082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS001G003082F01AtanArgument = N3.frac (1221219894323151891061) (23885034912500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (23885034912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23885034912499999999 rfl
  have hInt5 : (0 : Int) * 23885034912500000000 ≤ (1221219894323151891061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1221219894323151891061 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G003082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G003082F01AtanMagnitude = N3.frac (1221219894323151891061) (23885034912500000000) := rfl
  have hInt8 : (23885034912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23885034912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1221219894323151891061 : Int) * 23885034912500000000 = (1221219894323151891061 : Int) * 23885034912500000000 := rfl
  have hBridge11 : q11EdgeS001G003082F01AtanArgument = q11EdgeS001G003082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G003082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS001G003082F01AtanMagnitude = q11EdgeS001G003082F01AtanReduced := by
  have hBridge1 : q11EdgeS001G003082F01AtanMagnitude = N3.frac (1221219894323151891061) (23885034912500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (23885034912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23885034912499999999 rfl
  have hInt5 : (1 : Int) * 23885034912500000000 < (1221219894323151891061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1197334859410651891060 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G003082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (23885034912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1221219894323151891061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1221219894323151891061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 23885034912500000000 * (1221219894323151891061 : Int) = (23885034912500000000 : Int) * 1 * (1221219894323151891061 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G003082F01AtanMagnitude) = N3.frac (23885034912500000000) (1221219894323151891061) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G003082F01AtanReduced = N3.frac (23885034912500000000) (1221219894323151891061) := rfl
  have hInt14 : (1221219894323151891061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1221219894323151891061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (23885034912500000000 : Int) * 1221219894323151891061 = (23885034912500000000 : Int) * 1221219894323151891061 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G003082F01AtanMagnitude) = q11EdgeS001G003082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G003082F01AtanIndex_exact : atIdx q11EdgeS001G003082F01AtanReduced = q11EdgeS001G003082F01AtanIndex := by
  have hBridge1 : q11EdgeS001G003082F01AtanReduced = N3.frac (23885034912500000000) (1221219894323151891061) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1221219894323151891061 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1221219894323151891060 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (23885034912500000000 : Int) * 8 < (1 : Int) * 1221219894323151891061 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1030139615023151891060 rfl
  have hBridge13 : q11EdgeS001G003082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G003082F01AtanIndex]
theorem q11EdgeS001G003082F01AtanRatio_exact : (q11EdgeS001G003082F01AtanReduced - (q11EdgeS001G003082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS001G003082F01AtanReduced * ((q11EdgeS001G003082F01AtanIndex : Rat) / 4)) = q11EdgeS001G003082F01AtanRatio := by
  have hBridge1 : q11EdgeS001G003082F01AtanReduced = N3.frac (23885034912500000000) (1221219894323151891061) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G003082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G003082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G003082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G003082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1221219894323151891061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1221219894323151891061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((23885034912500000000 : Int) * 1 - (0 : Int) * 1221219894323151891061) * (1221219894323151891061 : Int) = (23885034912500000000 : Int) * 1221219894323151891061 * 1 := rfl
  have hBridge16 : (q11EdgeS001G003082F01AtanReduced - ((q11EdgeS001G003082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (23885034912500000000) (1221219894323151891061) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1221219894323151891061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23885034912500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1221219894323151891061 * 1 := rfl
  have hBridge22 : (q11EdgeS001G003082F01AtanReduced * ((q11EdgeS001G003082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G003082F01AtanReduced * ((q11EdgeS001G003082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1221219894323151891061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1221219894323151891061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (23885034912500000000 : Int) * 1 * (1221219894323151891061 : Int) = (23885034912500000000 : Int) * 1221219894323151891061 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G003082F01AtanReduced - ((q11EdgeS001G003082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G003082F01AtanReduced * ((q11EdgeS001G003082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (23885034912500000000) (1221219894323151891061) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G003082F01AtanRatio = N3.frac (23885034912500000000) (1221219894323151891061) := rfl
  have hInt35 : (1221219894323151891061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1221219894323151891061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (23885034912500000000 : Int) * 1221219894323151891061 = (23885034912500000000 : Int) * 1221219894323151891061 := rfl
  have hBridge38 : ((q11EdgeS001G003082F01AtanReduced - ((q11EdgeS001G003082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G003082F01AtanReduced * ((q11EdgeS001G003082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G003082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G003082F01AtanDown_exact : rdn q11EdgeS001G003082F01AtanRatio = q11EdgeS001G003082F01AtanDown := by
  have hBridge1 : q11EdgeS001G003082F01AtanRatio = N3.frac (23885034912500000000) (1221219894323151891061) := rfl
  have hInt2 : 0 < (1221219894323151891061 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (21504623154 : Int) * 1221219894323151891061 ≤ (23885034912500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 542379414830733773606 rfl
  have hInt4 : (23885034912500000000 : Int) * 1099511627776 < ((21504623154 : Int)+1) * 1221219894323151891061 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 678840479492418117454 rfl
  have hBridge5 : (rdn q11EdgeS001G003082F01AtanRatio) = N3.frac (21504623154) 1099511627776 := root129_rdn_cert (21504623154 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G003082F01AtanDown = N3.frac (10752311577) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21504623154 : Int) * 549755813888 = (10752311577 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G003082F01AtanRatio) = q11EdgeS001G003082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G003082F01AtanUp_exact : rup q11EdgeS001G003082F01AtanRatio = q11EdgeS001G003082F01AtanUp := by
  have hBridge1 : q11EdgeS001G003082F01AtanRatio = N3.frac (23885034912500000000) (1221219894323151891061) := rfl
  have hInt2 : 0 < (1221219894323151891061 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((21504623155 : Int)-1) * 1221219894323151891061 < (23885034912500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 542379414830733773605 rfl
  have hInt4 : (23885034912500000000 : Int) * 1099511627776 ≤ (21504623155 : Int) * 1221219894323151891061 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 678840479492418117455 rfl
  have hBridge5 : (rup q11EdgeS001G003082F01AtanRatio) = N3.frac (21504623155) 1099511627776 := root129_rup_cert (21504623155 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G003082F01AtanUp = N3.frac (21504623155) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21504623155 : Int) * 1099511627776 = (21504623155 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G003082F01AtanRatio) = q11EdgeS001G003082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G003082F01AtanH0 : Rat := ((138677380922167322872930864493596139269786543158893279284804579648538613515701051924990854758247246363408029082362179339 : Rat) / (55 * 2 ^ 390))
def q11EdgeS001G003082F01AtanH1 : Rat := ((458798167272569256644613907572512543303129884410391736958360254295493897102396296137833268364367 : Rat) / (165 * 2 ^ 312))
def q11EdgeS001G003082F01AtanH2 : Rat := ((303593888862822924313692347847579195549223125541656048615384050200469099 : Rat) / (55 * 2 ^ 234))
def q11EdgeS001G003082F01AtanH3 : Rat := ((1004483524045879650668208063492690504227222697255 : Rat) / (77 * 2 ^ 156))
def q11EdgeS001G003082F01AtanH4 : Rat := ((3323505494101990236399623 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G003082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G003082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G003082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G003082F01AtanP1 : Rat := ((115612204248888226929 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G003082F01AtanP2 : Rat := ((13366181771286648991773032535861400771041 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G003082F01AtanP3 : Rat := ((1545293736969758687579512829807021157515322029958667979563089 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G003082F01AtanP4 : Rat := ((178654815143075501498106640544925613611254380782453357208381568926220029304223681 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G003082F01AtanP5 : Rat := ((20654676978368614239889731560275856221436796506817128666588908206775780844535991781057577494903705649 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G003082F01AtanP6 : Rat := ((2387932733517961747636836267800786938258250635933367153515420854813207123380148365389997177198553409014737228571331221921 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G003082F01AtanH6_exact : hsum (-q11EdgeS001G003082F01AtanDown ^ 2) 6 0 = q11EdgeS001G003082F01AtanH6 := by
  have hBridge1 : q11EdgeS001G003082F01AtanDown = N3.frac (10752311577) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10752311577 : Int) * (10752311577 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (115612204248888226929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G003082F01AtanDown * q11EdgeS001G003082F01AtanDown) = N3.frac (115612204248888226929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082F01AtanDown ^ 2) = (q11EdgeS001G003082F01AtanDown * q11EdgeS001G003082F01AtanDown) := pow_two q11EdgeS001G003082F01AtanDown
  have hBridge8 : (q11EdgeS001G003082F01AtanDown ^ 2) = N3.frac (115612204248888226929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082F01AtanDown ^ 2)) = N3.frac (-115612204248888226929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (115612204248888226929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G003082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G003082F01AtanH5_exact : hsum (-q11EdgeS001G003082F01AtanDown ^ 2) 5 1 = q11EdgeS001G003082F01AtanH5 := by
  have hBridge1 : q11EdgeS001G003082F01AtanDown = N3.frac (10752311577) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10752311577 : Int) * (10752311577 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (115612204248888226929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G003082F01AtanDown * q11EdgeS001G003082F01AtanDown) = N3.frac (115612204248888226929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082F01AtanDown ^ 2) = (q11EdgeS001G003082F01AtanDown * q11EdgeS001G003082F01AtanDown) := pow_two q11EdgeS001G003082F01AtanDown
  have hBridge8 : (q11EdgeS001G003082F01AtanDown ^ 2) = N3.frac (115612204248888226929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082F01AtanDown ^ 2)) = N3.frac (-115612204248888226929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (115612204248888226929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-115612204248888226929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G003082F01AtanDown ^ 2)) * q11EdgeS001G003082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G003082F01AtanDown ^ 2)) * q11EdgeS001G003082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G003082F01AtanDown ^ 2)) * q11EdgeS001G003082F01AtanH6)) = q11EdgeS001G003082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082F01AtanDown ^ 2) 5 0 q11EdgeS001G003082F01AtanH6 q11EdgeS001G003082F01AtanH5 q11EdgeS001G003082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4c9964cb58392b33 : q11EdgeS001G003082F01AtanH4 = N3.frac (3323505494101990236399623) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G003082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082F01AtanH4_exact : hsum (-q11EdgeS001G003082F01AtanDown ^ 2) 4 2 = q11EdgeS001G003082F01AtanH4 := by
  have hBridge1 : q11EdgeS001G003082F01AtanDown = N3.frac (10752311577) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10752311577 : Int) * (10752311577 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (115612204248888226929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G003082F01AtanDown * q11EdgeS001G003082F01AtanDown) = N3.frac (115612204248888226929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082F01AtanDown ^ 2) = (q11EdgeS001G003082F01AtanDown * q11EdgeS001G003082F01AtanDown) := pow_two q11EdgeS001G003082F01AtanDown
  have hBridge8 : (q11EdgeS001G003082F01AtanDown ^ 2) = N3.frac (115612204248888226929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082F01AtanDown ^ 2)) = N3.frac (-115612204248888226929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (115612204248888226929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082F01AtanH4 = N3.frac (3323505494101990236399623) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4c9964cb58392b33
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-115612204248888226929 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-115612204248888226929 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G003082F01AtanDown ^ 2)) * q11EdgeS001G003082F01AtanH5) = N3.frac (-115612204248888226929) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-115612204248888226929 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3323505494101990236399623 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G003082F01AtanDown ^ 2)) * q11EdgeS001G003082F01AtanH5)) = N3.frac (3323505494101990236399623) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3323505494101990236399623 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3323505494101990236399623 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G003082F01AtanDown ^ 2)) * q11EdgeS001G003082F01AtanH5)) = q11EdgeS001G003082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082F01AtanDown ^ 2) 4 1 q11EdgeS001G003082F01AtanH5 q11EdgeS001G003082F01AtanH4 q11EdgeS001G003082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_01c9263ced4e3aea : q11EdgeS001G003082F01AtanH3 = N3.frac (1004483524045879650668208063492690504227222697255) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G003082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082F01AtanH3_exact : hsum (-q11EdgeS001G003082F01AtanDown ^ 2) 3 3 = q11EdgeS001G003082F01AtanH3 := by
  have hBridge1 : q11EdgeS001G003082F01AtanDown = N3.frac (10752311577) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10752311577 : Int) * (10752311577 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (115612204248888226929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G003082F01AtanDown * q11EdgeS001G003082F01AtanDown) = N3.frac (115612204248888226929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082F01AtanDown ^ 2) = (q11EdgeS001G003082F01AtanDown * q11EdgeS001G003082F01AtanDown) := pow_two q11EdgeS001G003082F01AtanDown
  have hBridge8 : (q11EdgeS001G003082F01AtanDown ^ 2) = N3.frac (115612204248888226929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082F01AtanDown ^ 2)) = N3.frac (-115612204248888226929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (115612204248888226929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082F01AtanH3 = N3.frac (1004483524045879650668208063492690504227222697255) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_01c9263ced4e3aea
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082F01AtanH4 = N3.frac (3323505494101990236399623) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4c9964cb58392b33
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-115612204248888226929 : Int) * (3323505494101990236399623 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-42693088445157942403608428536295969461560863 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G003082F01AtanDown ^ 2)) * q11EdgeS001G003082F01AtanH4) = N3.frac (-42693088445157942403608428536295969461560863) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-42693088445157942403608428536295969461560863 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004483524045879650668208063492690504227222697255 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G003082F01AtanDown ^ 2)) * q11EdgeS001G003082F01AtanH4)) = N3.frac (1004483524045879650668208063492690504227222697255) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004483524045879650668208063492690504227222697255 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004483524045879650668208063492690504227222697255 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G003082F01AtanDown ^ 2)) * q11EdgeS001G003082F01AtanH4)) = q11EdgeS001G003082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082F01AtanDown ^ 2) 3 2 q11EdgeS001G003082F01AtanH4 q11EdgeS001G003082F01AtanH3 q11EdgeS001G003082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_37c9a61760c1c1b2 : q11EdgeS001G003082F01AtanH2 = N3.frac (303593888862822924313692347847579195549223125541656048615384050200469099) (((55 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G003082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082F01AtanH2_exact : hsum (-q11EdgeS001G003082F01AtanDown ^ 2) 2 4 = q11EdgeS001G003082F01AtanH2 := by
  have hBridge1 : q11EdgeS001G003082F01AtanDown = N3.frac (10752311577) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10752311577 : Int) * (10752311577 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (115612204248888226929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G003082F01AtanDown * q11EdgeS001G003082F01AtanDown) = N3.frac (115612204248888226929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082F01AtanDown ^ 2) = (q11EdgeS001G003082F01AtanDown * q11EdgeS001G003082F01AtanDown) := pow_two q11EdgeS001G003082F01AtanDown
  have hBridge8 : (q11EdgeS001G003082F01AtanDown ^ 2) = N3.frac (115612204248888226929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082F01AtanDown ^ 2)) = N3.frac (-115612204248888226929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (115612204248888226929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082F01AtanH2 = N3.frac (303593888862822924313692347847579195549223125541656048615384050200469099) (((55 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_37c9a61760c1c1b2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082F01AtanH3 = N3.frac (1004483524045879650668208063492690504227222697255) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_01c9263ced4e3aea
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-115612204248888226929 : Int) * (1004483524045879650668208063492690504227222697255 : Int) * (((11 * 2 ^ 234 : Nat) : Int) : Int) = (-16590079192376466687382018521984871725133846768191962353403129339985 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G003082F01AtanDown ^ 2)) * q11EdgeS001G003082F01AtanH3) = N3.frac (-16590079192376466687382018521984871725133846768191962353403129339985) (((11 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 234 : Nat) : Int) + (-16590079192376466687382018521984871725133846768191962353403129339985 : Int) * 5) * (((55 * 2 ^ 234 : Nat) : Int) : Int) = (303593888862822924313692347847579195549223125541656048615384050200469099 : Int) * 5 * ((11 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G003082F01AtanDown ^ 2)) * q11EdgeS001G003082F01AtanH3)) = N3.frac (303593888862822924313692347847579195549223125541656048615384050200469099) (((55 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (303593888862822924313692347847579195549223125541656048615384050200469099 : Int) * ((55 * 2 ^ 234 : Nat) : Int) = (303593888862822924313692347847579195549223125541656048615384050200469099 : Int) * ((55 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G003082F01AtanDown ^ 2)) * q11EdgeS001G003082F01AtanH3)) = q11EdgeS001G003082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082F01AtanDown ^ 2) 2 3 q11EdgeS001G003082F01AtanH3 q11EdgeS001G003082F01AtanH2 q11EdgeS001G003082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_68c3ce53da9f3e9e : q11EdgeS001G003082F01AtanH1 = N3.frac (458798167272569256644613907572512543303129884410391736958360254295493897102396296137833268364367) (((165 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G003082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082F01AtanH1_exact : hsum (-q11EdgeS001G003082F01AtanDown ^ 2) 1 5 = q11EdgeS001G003082F01AtanH1 := by
  have hBridge1 : q11EdgeS001G003082F01AtanDown = N3.frac (10752311577) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10752311577 : Int) * (10752311577 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (115612204248888226929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G003082F01AtanDown * q11EdgeS001G003082F01AtanDown) = N3.frac (115612204248888226929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082F01AtanDown ^ 2) = (q11EdgeS001G003082F01AtanDown * q11EdgeS001G003082F01AtanDown) := pow_two q11EdgeS001G003082F01AtanDown
  have hBridge8 : (q11EdgeS001G003082F01AtanDown ^ 2) = N3.frac (115612204248888226929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082F01AtanDown ^ 2)) = N3.frac (-115612204248888226929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (115612204248888226929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082F01AtanH1 = N3.frac (458798167272569256644613907572512543303129884410391736958360254295493897102396296137833268364367) (((165 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_68c3ce53da9f3e9e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082F01AtanH2 = N3.frac (303593888862822924313692347847579195549223125541656048615384050200469099) (((55 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_37c9a61760c1c1b2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-115612204248888226929 : Int) * (303593888862822924313692347847579195549223125541656048615384050200469099 : Int) * (((55 * 2 ^ 312 : Nat) : Int) : Int) = (-35099158687922956647179037450722939514971771556793861649822045020374036096065677054164166971 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((55 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G003082F01AtanDown ^ 2)) * q11EdgeS001G003082F01AtanH2) = N3.frac (-35099158687922956647179037450722939514971771556793861649822045020374036096065677054164166971) (((55 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 312 : Nat) : Int) + (-35099158687922956647179037450722939514971771556793861649822045020374036096065677054164166971 : Int) * 3) * (((165 * 2 ^ 312 : Nat) : Int) : Int) = (458798167272569256644613907572512543303129884410391736958360254295493897102396296137833268364367 : Int) * 3 * ((55 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G003082F01AtanDown ^ 2)) * q11EdgeS001G003082F01AtanH2)) = N3.frac (458798167272569256644613907572512543303129884410391736958360254295493897102396296137833268364367) (((165 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (458798167272569256644613907572512543303129884410391736958360254295493897102396296137833268364367 : Int) * ((165 * 2 ^ 312 : Nat) : Int) = (458798167272569256644613907572512543303129884410391736958360254295493897102396296137833268364367 : Int) * ((165 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G003082F01AtanDown ^ 2)) * q11EdgeS001G003082F01AtanH2)) = q11EdgeS001G003082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082F01AtanDown ^ 2) 1 4 q11EdgeS001G003082F01AtanH2 q11EdgeS001G003082F01AtanH1 q11EdgeS001G003082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0ce3b547a9bd56da : q11EdgeS001G003082F01AtanH0 = N3.frac (138677380922167322872930864493596139269786543158893279284804579648538613515701051924990854758247246363408029082362179339) (((55 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G003082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082F01AtanH0_exact : hsum (-q11EdgeS001G003082F01AtanDown ^ 2) 0 6 = q11EdgeS001G003082F01AtanH0 := by
  have hBridge1 : q11EdgeS001G003082F01AtanDown = N3.frac (10752311577) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10752311577 : Int) * (10752311577 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (115612204248888226929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G003082F01AtanDown * q11EdgeS001G003082F01AtanDown) = N3.frac (115612204248888226929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082F01AtanDown ^ 2) = (q11EdgeS001G003082F01AtanDown * q11EdgeS001G003082F01AtanDown) := pow_two q11EdgeS001G003082F01AtanDown
  have hBridge8 : (q11EdgeS001G003082F01AtanDown ^ 2) = N3.frac (115612204248888226929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082F01AtanDown ^ 2)) = N3.frac (-115612204248888226929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (115612204248888226929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082F01AtanH0 = N3.frac (138677380922167322872930864493596139269786543158893279284804579648538613515701051924990854758247246363408029082362179339) (((55 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0ce3b547a9bd56da
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082F01AtanH1 = N3.frac (458798167272569256644613907572512543303129884410391736958360254295493897102396296137833268364367) (((165 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_68c3ce53da9f3e9e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-115612204248888226929 : Int) * (458798167272569256644613907572512543303129884410391736958360254295493897102396296137833268364367 : Int) * (((55 * 2 ^ 390 : Nat) : Int) : Int) = (-17680889141243954291356658909381324094139073145092986373413134406327119969129427187362458947656692231301443517812981 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((165 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G003082F01AtanDown ^ 2)) * q11EdgeS001G003082F01AtanH1) = N3.frac (-17680889141243954291356658909381324094139073145092986373413134406327119969129427187362458947656692231301443517812981) (((55 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 390 : Nat) : Int) + (-17680889141243954291356658909381324094139073145092986373413134406327119969129427187362458947656692231301443517812981 : Int) * 1) * (((55 * 2 ^ 390 : Nat) : Int) : Int) = (138677380922167322872930864493596139269786543158893279284804579648538613515701051924990854758247246363408029082362179339 : Int) * 1 * ((55 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G003082F01AtanDown ^ 2)) * q11EdgeS001G003082F01AtanH1)) = N3.frac (138677380922167322872930864493596139269786543158893279284804579648538613515701051924990854758247246363408029082362179339) (((55 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (138677380922167322872930864493596139269786543158893279284804579648538613515701051924990854758247246363408029082362179339 : Int) * ((55 * 2 ^ 390 : Nat) : Int) = (138677380922167322872930864493596139269786543158893279284804579648538613515701051924990854758247246363408029082362179339 : Int) * ((55 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G003082F01AtanDown ^ 2)) * q11EdgeS001G003082F01AtanH1)) = q11EdgeS001G003082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082F01AtanDown ^ 2) 0 5 q11EdgeS001G003082F01AtanH1 q11EdgeS001G003082F01AtanH0 q11EdgeS001G003082F01AtanH1_exact hBridge33
theorem q11EdgeS001G003082F01AtanP0_exact : (q11EdgeS001G003082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G003082F01AtanP0 := by
  have hBridge1 : q11EdgeS001G003082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G003082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c58f6bb9810a277c : q11EdgeS001G003082F01AtanP1 = N3.frac (115612204248888226929) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G003082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082F01AtanP1_exact : (q11EdgeS001G003082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G003082F01AtanP1 := by
  have hBridge1 : q11EdgeS001G003082F01AtanP1 = N3.frac (115612204248888226929) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c58f6bb9810a277c
  have hBridge2 : q11EdgeS001G003082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G003082F01AtanDown = N3.frac (10752311577) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10752311577 : Int) * (10752311577 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (115612204248888226929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G003082F01AtanDown * q11EdgeS001G003082F01AtanDown) = N3.frac (115612204248888226929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082F01AtanDown ^ 2) = (q11EdgeS001G003082F01AtanDown * q11EdgeS001G003082F01AtanDown) := pow_two q11EdgeS001G003082F01AtanDown
  have hBridge10 : (q11EdgeS001G003082F01AtanDown ^ 2) = N3.frac (115612204248888226929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (115612204248888226929 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (115612204248888226929 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082F01AtanP0 * (q11EdgeS001G003082F01AtanDown ^ 2)) = N3.frac (115612204248888226929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (115612204248888226929 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (115612204248888226929 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082F01AtanP0 * (q11EdgeS001G003082F01AtanDown ^ 2)) = q11EdgeS001G003082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082F01AtanDown ^ 2) 0 q11EdgeS001G003082F01AtanP0 q11EdgeS001G003082F01AtanP1 q11EdgeS001G003082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_bdf9509d6e982369 : q11EdgeS001G003082F01AtanP2 = N3.frac (13366181771286648991773032535861400771041) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G003082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082F01AtanP2_exact : (q11EdgeS001G003082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G003082F01AtanP2 := by
  have hBridge1 : q11EdgeS001G003082F01AtanP2 = N3.frac (13366181771286648991773032535861400771041) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_bdf9509d6e982369
  have hBridge2 : q11EdgeS001G003082F01AtanP1 = N3.frac (115612204248888226929) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c58f6bb9810a277c
  have hBridge3 : q11EdgeS001G003082F01AtanDown = N3.frac (10752311577) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10752311577 : Int) * (10752311577 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (115612204248888226929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G003082F01AtanDown * q11EdgeS001G003082F01AtanDown) = N3.frac (115612204248888226929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082F01AtanDown ^ 2) = (q11EdgeS001G003082F01AtanDown * q11EdgeS001G003082F01AtanDown) := pow_two q11EdgeS001G003082F01AtanDown
  have hBridge10 : (q11EdgeS001G003082F01AtanDown ^ 2) = N3.frac (115612204248888226929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (115612204248888226929 : Int) * (115612204248888226929 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (13366181771286648991773032535861400771041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082F01AtanP1 * (q11EdgeS001G003082F01AtanDown ^ 2)) = N3.frac (13366181771286648991773032535861400771041) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13366181771286648991773032535861400771041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (13366181771286648991773032535861400771041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082F01AtanP1 * (q11EdgeS001G003082F01AtanDown ^ 2)) = q11EdgeS001G003082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082F01AtanDown ^ 2) 1 q11EdgeS001G003082F01AtanP1 q11EdgeS001G003082F01AtanP2 q11EdgeS001G003082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f5765ceb6bc51a8f : q11EdgeS001G003082F01AtanP3 = N3.frac (1545293736969758687579512829807021157515322029958667979563089) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G003082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082F01AtanP3_exact : (q11EdgeS001G003082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G003082F01AtanP3 := by
  have hBridge1 : q11EdgeS001G003082F01AtanP3 = N3.frac (1545293736969758687579512829807021157515322029958667979563089) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f5765ceb6bc51a8f
  have hBridge2 : q11EdgeS001G003082F01AtanP2 = N3.frac (13366181771286648991773032535861400771041) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_bdf9509d6e982369
  have hBridge3 : q11EdgeS001G003082F01AtanDown = N3.frac (10752311577) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10752311577 : Int) * (10752311577 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (115612204248888226929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G003082F01AtanDown * q11EdgeS001G003082F01AtanDown) = N3.frac (115612204248888226929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082F01AtanDown ^ 2) = (q11EdgeS001G003082F01AtanDown * q11EdgeS001G003082F01AtanDown) := pow_two q11EdgeS001G003082F01AtanDown
  have hBridge10 : (q11EdgeS001G003082F01AtanDown ^ 2) = N3.frac (115612204248888226929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13366181771286648991773032535861400771041 : Int) * (115612204248888226929 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1545293736969758687579512829807021157515322029958667979563089 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082F01AtanP2 * (q11EdgeS001G003082F01AtanDown ^ 2)) = N3.frac (1545293736969758687579512829807021157515322029958667979563089) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1545293736969758687579512829807021157515322029958667979563089 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1545293736969758687579512829807021157515322029958667979563089 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082F01AtanP2 * (q11EdgeS001G003082F01AtanDown ^ 2)) = q11EdgeS001G003082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082F01AtanDown ^ 2) 2 q11EdgeS001G003082F01AtanP2 q11EdgeS001G003082F01AtanP3 q11EdgeS001G003082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_dee3c4fc8293339d : q11EdgeS001G003082F01AtanP4 = N3.frac (178654815143075501498106640544925613611254380782453357208381568926220029304223681) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G003082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082F01AtanP4_exact : (q11EdgeS001G003082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G003082F01AtanP4 := by
  have hBridge1 : q11EdgeS001G003082F01AtanP4 = N3.frac (178654815143075501498106640544925613611254380782453357208381568926220029304223681) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_dee3c4fc8293339d
  have hBridge2 : q11EdgeS001G003082F01AtanP3 = N3.frac (1545293736969758687579512829807021157515322029958667979563089) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f5765ceb6bc51a8f
  have hBridge3 : q11EdgeS001G003082F01AtanDown = N3.frac (10752311577) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10752311577 : Int) * (10752311577 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (115612204248888226929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G003082F01AtanDown * q11EdgeS001G003082F01AtanDown) = N3.frac (115612204248888226929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082F01AtanDown ^ 2) = (q11EdgeS001G003082F01AtanDown * q11EdgeS001G003082F01AtanDown) := pow_two q11EdgeS001G003082F01AtanDown
  have hBridge10 : (q11EdgeS001G003082F01AtanDown ^ 2) = N3.frac (115612204248888226929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1545293736969758687579512829807021157515322029958667979563089 : Int) * (115612204248888226929 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (178654815143075501498106640544925613611254380782453357208381568926220029304223681 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082F01AtanP3 * (q11EdgeS001G003082F01AtanDown ^ 2)) = N3.frac (178654815143075501498106640544925613611254380782453357208381568926220029304223681) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (178654815143075501498106640544925613611254380782453357208381568926220029304223681 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (178654815143075501498106640544925613611254380782453357208381568926220029304223681 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082F01AtanP3 * (q11EdgeS001G003082F01AtanDown ^ 2)) = q11EdgeS001G003082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082F01AtanDown ^ 2) 3 q11EdgeS001G003082F01AtanP3 q11EdgeS001G003082F01AtanP4 q11EdgeS001G003082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e50e5b2f9e39ac65 : q11EdgeS001G003082F01AtanP5 = N3.frac (20654676978368614239889731560275856221436796506817128666588908206775780844535991781057577494903705649) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G003082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082F01AtanP5_exact : (q11EdgeS001G003082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G003082F01AtanP5 := by
  have hBridge1 : q11EdgeS001G003082F01AtanP5 = N3.frac (20654676978368614239889731560275856221436796506817128666588908206775780844535991781057577494903705649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e50e5b2f9e39ac65
  have hBridge2 : q11EdgeS001G003082F01AtanP4 = N3.frac (178654815143075501498106640544925613611254380782453357208381568926220029304223681) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_dee3c4fc8293339d
  have hBridge3 : q11EdgeS001G003082F01AtanDown = N3.frac (10752311577) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10752311577 : Int) * (10752311577 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (115612204248888226929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G003082F01AtanDown * q11EdgeS001G003082F01AtanDown) = N3.frac (115612204248888226929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082F01AtanDown ^ 2) = (q11EdgeS001G003082F01AtanDown * q11EdgeS001G003082F01AtanDown) := pow_two q11EdgeS001G003082F01AtanDown
  have hBridge10 : (q11EdgeS001G003082F01AtanDown ^ 2) = N3.frac (115612204248888226929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (178654815143075501498106640544925613611254380782453357208381568926220029304223681 : Int) * (115612204248888226929 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (20654676978368614239889731560275856221436796506817128666588908206775780844535991781057577494903705649 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082F01AtanP4 * (q11EdgeS001G003082F01AtanDown ^ 2)) = N3.frac (20654676978368614239889731560275856221436796506817128666588908206775780844535991781057577494903705649) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20654676978368614239889731560275856221436796506817128666588908206775780844535991781057577494903705649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (20654676978368614239889731560275856221436796506817128666588908206775780844535991781057577494903705649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082F01AtanP4 * (q11EdgeS001G003082F01AtanDown ^ 2)) = q11EdgeS001G003082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082F01AtanDown ^ 2) 4 q11EdgeS001G003082F01AtanP4 q11EdgeS001G003082F01AtanP5 q11EdgeS001G003082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c10813646e38847e : q11EdgeS001G003082F01AtanP6 = N3.frac (2387932733517961747636836267800786938258250635933367153515420854813207123380148365389997177198553409014737228571331221921) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G003082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082F01AtanP6_exact : (q11EdgeS001G003082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G003082F01AtanP6 := by
  have hBridge1 : q11EdgeS001G003082F01AtanP6 = N3.frac (2387932733517961747636836267800786938258250635933367153515420854813207123380148365389997177198553409014737228571331221921) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c10813646e38847e
  have hBridge2 : q11EdgeS001G003082F01AtanP5 = N3.frac (20654676978368614239889731560275856221436796506817128666588908206775780844535991781057577494903705649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e50e5b2f9e39ac65
  have hBridge3 : q11EdgeS001G003082F01AtanDown = N3.frac (10752311577) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10752311577 : Int) * (10752311577 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (115612204248888226929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G003082F01AtanDown * q11EdgeS001G003082F01AtanDown) = N3.frac (115612204248888226929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082F01AtanDown ^ 2) = (q11EdgeS001G003082F01AtanDown * q11EdgeS001G003082F01AtanDown) := pow_two q11EdgeS001G003082F01AtanDown
  have hBridge10 : (q11EdgeS001G003082F01AtanDown ^ 2) = N3.frac (115612204248888226929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20654676978368614239889731560275856221436796506817128666588908206775780844535991781057577494903705649 : Int) * (115612204248888226929 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (2387932733517961747636836267800786938258250635933367153515420854813207123380148365389997177198553409014737228571331221921 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082F01AtanP5 * (q11EdgeS001G003082F01AtanDown ^ 2)) = N3.frac (2387932733517961747636836267800786938258250635933367153515420854813207123380148365389997177198553409014737228571331221921) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2387932733517961747636836267800786938258250635933367153515420854813207123380148365389997177198553409014737228571331221921 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (2387932733517961747636836267800786938258250635933367153515420854813207123380148365389997177198553409014737228571331221921 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082F01AtanP5 * (q11EdgeS001G003082F01AtanDown ^ 2)) = q11EdgeS001G003082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082F01AtanDown ^ 2) 5 q11EdgeS001G003082F01AtanP5 q11EdgeS001G003082F01AtanP6 q11EdgeS001G003082F01AtanP5_exact hBridge19
def q11EdgeS001G003082F01AtanSeries : QI := ⟨((5858554653746886571269978616271188442957738990288280634586265726625471284387553260465835769094792599425198164603092552765292076093269919025223905302364481 : Rat) / (715 * 2 ^ 507)), ((5858554654019353638347501982900627285543600524792262074720222946603644102017373746942185627092328783777307454474030937215959141928509912502021936342023871 : Rat) / (715 * 2 ^ 507))⟩
def q11EdgeS001G003082F01AtanShifted : QI := ⟨((5858554653746886571269978616271188442957738990288280634586265726625471284387553260465835769094792599425198164603092552765292076093269919025223905302364481 : Rat) / (715 * 2 ^ 507)), ((5858554654019353638347501982900627285543600524792262074720222946603644102017373746942185627092328783777307454474030937215959141928509912502021936342023871 : Rat) / (715 * 2 ^ 507))⟩
def q11EdgeS001G003082F01AtanPositive : QI := ⟨((8863863405871381242282657689516876010555820516183929892460955463138435115187303927370603627567908603887702084388547628433133070763167413873056516539279884650415298600317 : Rat) / (13637542724609375 * 2 ^ 507)), ((8863863405876578139189995391482259795084627148030782973442940414543912243507947821881199725194257390445218061945143852774771880205535186585203577842133593792360243634819 : Rat) / (13637542724609375 * 2 ^ 507))⟩
def q11EdgeS001G003082F01AtanValue : QI := ⟨((1705606944439 : Rat) / 1099511627776), ((1705606944441 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_976928255ed2b8d2 : q11EdgeS001G003082F01AtanSeries.lo = N3.frac (5858554653746886571269978616271188442957738990288280634586265726625471284387553260465835769094792599425198164603092552765292076093269919025223905302364481) (((715 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G003082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fbd28fce0dcce1c8 : q11EdgeS001G003082F01AtanSeries.hi = N3.frac (5858554654019353638347501982900627285543600524792262074720222946603644102017373746942185627092328783777307454474030937215959141928509912502021936342023871) (((715 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G003082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082F01AtanSeries_exact : atser q11EdgeS001G003082F01AtanRatio = q11EdgeS001G003082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G003082F01AtanRatio q11EdgeS001G003082F01AtanDown q11EdgeS001G003082F01AtanUp q11EdgeS001G003082F01AtanH0 q11EdgeS001G003082F01AtanP6 q11EdgeS001G003082F01AtanSeries
    q11EdgeS001G003082F01AtanDown_exact q11EdgeS001G003082F01AtanUp_exact q11EdgeS001G003082F01AtanH0_exact q11EdgeS001G003082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082F01AtanDown = N3.frac (10752311577) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G003082F01AtanUp = N3.frac (21504623155) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G003082F01AtanH0 = N3.frac (138677380922167322872930864493596139269786543158893279284804579648538613515701051924990854758247246363408029082362179339) (((55 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0ce3b547a9bd56da
  have hBridge7 : q11EdgeS001G003082F01AtanP6 = N3.frac (2387932733517961747636836267800786938258250635933367153515420854813207123380148365389997177198553409014737228571331221921) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c10813646e38847e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (10752311577 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10752311577 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G003082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (10752311577 : Int) * (138677380922167322872930864493596139269786543158893279284804579648538613515701051924990854758247246363408029082362179339 : Int) * (((55 * 2 ^ 429 : Nat) : Int) : Int) = (1491102408357458641657711434215112010633030174326178357361498561937600325236401091884157303236227403301643300277035547413679907603 : Int) * 549755813888 * ((55 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G003082F01AtanDown * q11EdgeS001G003082F01AtanH0) = N3.frac (1491102408357458641657711434215112010633030174326178357361498561937600325236401091884157303236227403301643300277035547413679907603) (((55 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (10752311577 : Int) * (2387932733517961747636836267800786938258250635933367153515420854813207123380148365389997177198553409014737228571331221921 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (25675796775702436036558706993927873725944572528513955845335395905235283125219236641160492768389326247401975266380419867762724479417 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G003082F01AtanDown * q11EdgeS001G003082F01AtanP6) = N3.frac (25675796775702436036558706993927873725944572528513955845335395905235283125219236641160492768389326247401975266380419867762724479417) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (25675796775702436036558706993927873725944572528513955845335395905235283125219236641160492768389326247401975266380419867762724479417 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (25675796775702436036558706993927873725944572528513955845335395905235283125219236641160492768389326247401975266380419867762724479417 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G003082F01AtanDown * q11EdgeS001G003082F01AtanP6) / (13 : Rat)) = N3.frac (25675796775702436036558706993927873725944572528513955845335395905235283125219236641160492768389326247401975266380419867762724479417) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((1491102408357458641657711434215112010633030174326178357361498561937600325236401091884157303236227403301643300277035547413679907603 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (25675796775702436036558706993927873725944572528513955845335395905235283125219236641160492768389326247401975266380419867762724479417 : Int) * ((55 * 2 ^ 429 : Nat) : Int)) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (5858554653746886571269978616271188442957738990288280634586265726625471284387553260465835769094792599425198164603092552765292076093269919025223905302364481 : Int) * ((55 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G003082F01AtanDown * q11EdgeS001G003082F01AtanH0) - ((q11EdgeS001G003082F01AtanDown * q11EdgeS001G003082F01AtanP6) / (13 : Rat))) = N3.frac (5858554653746886571269978616271188442957738990288280634586265726625471284387553260465835769094792599425198164603092552765292076093269919025223905302364481) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((1491102408357458641657711434215112010633030174326178357361498561937600325236401091884157303236227403301643300277035547413679907603 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (25675796775702436036558706993927873725944572528513955845335395905235283125219236641160492768389326247401975266380419867762724479417 : Int) * ((55 * 2 ^ 429 : Nat) : Int)) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (5858554653746886571272802953916515710921760448057612700696119629603607819530540154015411650238566715455725818807615378652506293372571765210677804995100351 : Int) * ((55 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G003082F01AtanDown * q11EdgeS001G003082F01AtanH0) + ((q11EdgeS001G003082F01AtanDown * q11EdgeS001G003082F01AtanP6) / (13 : Rat))) = N3.frac (5858554653746886571272802953916515710921760448057612700696119629603607819530540154015411650238566715455725818807615378652506293372571765210677804995100351) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((21504623155 : Int) * 549755813888 - (10752311577 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G003082F01AtanUp - q11EdgeS001G003082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((5858554653746886571272802953916515710921760448057612700696119629603607819530540154015411650238566715455725818807615378652506293372571765210677804995100351 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 507 : Nat) : Int)) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (5858554654019353638347501982900627285543600524792262074720222946603644102017373746942185627092328783777307454474030937215959141928509912502021936342023871 : Int) * ((715 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G003082F01AtanDown * q11EdgeS001G003082F01AtanH0) + ((q11EdgeS001G003082F01AtanDown * q11EdgeS001G003082F01AtanP6) / (13 : Rat))) + (q11EdgeS001G003082F01AtanUp - q11EdgeS001G003082F01AtanDown)) = N3.frac (5858554654019353638347501982900627285543600524792262074720222946603644102017373746942185627092328783777307454474030937215959141928509912502021936342023871) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G003082F01AtanSeries.lo = N3.frac (5858554653746886571269978616271188442957738990288280634586265726625471284387553260465835769094792599425198164603092552765292076093269919025223905302364481) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_976928255ed2b8d2
  have hBridge52 : q11EdgeS001G003082F01AtanSeries.hi = N3.frac (5858554654019353638347501982900627285543600524792262074720222946603644102017373746942185627092328783777307454474030937215959141928509912502021936342023871) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fbd28fce0dcce1c8
  have hInt53 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (5858554653746886571269978616271188442957738990288280634586265726625471284387553260465835769094792599425198164603092552765292076093269919025223905302364481 : Int) * ((715 * 2 ^ 507 : Nat) : Int) = (5858554653746886571269978616271188442957738990288280634586265726625471284387553260465835769094792599425198164603092552765292076093269919025223905302364481 : Int) * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G003082F01AtanDown * q11EdgeS001G003082F01AtanH0) - ((q11EdgeS001G003082F01AtanDown * q11EdgeS001G003082F01AtanP6) / (13 : Rat))) = q11EdgeS001G003082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (5858554654019353638347501982900627285543600524792262074720222946603644102017373746942185627092328783777307454474030937215959141928509912502021936342023871 : Int) * ((715 * 2 ^ 507 : Nat) : Int) = (5858554654019353638347501982900627285543600524792262074720222946603644102017373746942185627092328783777307454474030937215959141928509912502021936342023871 : Int) * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G003082F01AtanDown * q11EdgeS001G003082F01AtanH0) + ((q11EdgeS001G003082F01AtanDown * q11EdgeS001G003082F01AtanP6) / (13 : Rat))) + (q11EdgeS001G003082F01AtanUp - q11EdgeS001G003082F01AtanDown)) = q11EdgeS001G003082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a3fdc61d40680299 : q11EdgeS001G003082F01AtanShifted.lo = N3.frac (5858554653746886571269978616271188442957738990288280634586265726625471284387553260465835769094792599425198164603092552765292076093269919025223905302364481) (((715 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G003082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3d215d6b1c8093e3 : q11EdgeS001G003082F01AtanShifted.hi = N3.frac (5858554654019353638347501982900627285543600524792262074720222946603644102017373746942185627092328783777307454474030937215959141928509912502021936342023871) (((715 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G003082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082F01AtanShifted_exact : atanS q11EdgeS001G003082F01AtanReduced = q11EdgeS001G003082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G003082F01AtanReduced q11EdgeS001G003082F01AtanRatio q11EdgeS001G003082F01AtanIndex q11EdgeS001G003082F01AtanSeries q11EdgeS001G003082F01AtanShifted
    q11EdgeS001G003082F01AtanIndex_exact q11EdgeS001G003082F01AtanRatio_exact q11EdgeS001G003082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082F01AtanSeries.lo = N3.frac (5858554653746886571269978616271188442957738990288280634586265726625471284387553260465835769094792599425198164603092552765292076093269919025223905302364481) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_976928255ed2b8d2
  have hBridge5 : q11EdgeS001G003082F01AtanSeries.hi = N3.frac (5858554654019353638347501982900627285543600524792262074720222946603644102017373746942185627092328783777307454474030937215959141928509912502021936342023871) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fbd28fce0dcce1c8
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt8 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt9 : ((0 : Int) * ((715 * 2 ^ 507 : Nat) : Int) + (5858554653746886571269978616271188442957738990288280634586265726625471284387553260465835769094792599425198164603092552765292076093269919025223905302364481 : Int) * 1) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (5858554653746886571269978616271188442957738990288280634586265726625471284387553260465835769094792599425198164603092552765292076093269919025223905302364481 : Int) * 1 * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G003082F01AtanSeries.lo) = N3.frac (5858554653746886571269978616271188442957738990288280634586265726625471284387553260465835769094792599425198164603092552765292076093269919025223905302364481) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt13 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt14 : ((0 : Int) * ((715 * 2 ^ 507 : Nat) : Int) + (5858554654019353638347501982900627285543600524792262074720222946603644102017373746942185627092328783777307454474030937215959141928509912502021936342023871 : Int) * 1) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (5858554654019353638347501982900627285543600524792262074720222946603644102017373746942185627092328783777307454474030937215959141928509912502021936342023871 : Int) * 1 * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G003082F01AtanSeries.hi) = N3.frac (5858554654019353638347501982900627285543600524792262074720222946603644102017373746942185627092328783777307454474030937215959141928509912502021936342023871) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G003082F01AtanShifted.lo = N3.frac (5858554653746886571269978616271188442957738990288280634586265726625471284387553260465835769094792599425198164603092552765292076093269919025223905302364481) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a3fdc61d40680299
  have hBridge17 : q11EdgeS001G003082F01AtanShifted.hi = N3.frac (5858554654019353638347501982900627285543600524792262074720222946603644102017373746942185627092328783777307454474030937215959141928509912502021936342023871) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3d215d6b1c8093e3
  have hInt18 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt19 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt20 : (5858554653746886571269978616271188442957738990288280634586265726625471284387553260465835769094792599425198164603092552765292076093269919025223905302364481 : Int) * ((715 * 2 ^ 507 : Nat) : Int) = (5858554653746886571269978616271188442957738990288280634586265726625471284387553260465835769094792599425198164603092552765292076093269919025223905302364481 : Int) * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G003082F01AtanSeries.lo) = q11EdgeS001G003082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt23 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt24 : (5858554654019353638347501982900627285543600524792262074720222946603644102017373746942185627092328783777307454474030937215959141928509912502021936342023871 : Int) * ((715 * 2 ^ 507 : Nat) : Int) = (5858554654019353638347501982900627285543600524792262074720222946603644102017373746942185627092328783777307454474030937215959141928509912502021936342023871 : Int) * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G003082F01AtanSeries.hi) = q11EdgeS001G003082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G003082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_2ba7302a419bd137 : q11EdgeS001G003082F01AtanPositive.lo = N3.frac (8863863405871381242282657689516876010555820516183929892460955463138435115187303927370603627567908603887702084388547628433133070763167413873056516539279884650415298600317) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G003082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_78f3eb737f51a8bb : q11EdgeS001G003082F01AtanPositive.hi = N3.frac (8863863405876578139189995391482259795084627148030782973442940414543912243507947821881199725194257390445218061945143852774771880205535186585203577842133593792360243634819) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G003082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082F01AtanPositive_exact : atanP q11EdgeS001G003082F01AtanMagnitude = q11EdgeS001G003082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G003082F01AtanMagnitude q11EdgeS001G003082F01AtanReduced q11EdgeS001G003082F01AtanShifted q11EdgeS001G003082F01AtanPositive
    q11EdgeS001G003082F01AtanReduced_exact q11EdgeS001G003082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082F01AtanMagnitude = N3.frac (1221219894323151891061) (23885034912500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (23885034912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23885034912499999999 rfl
  have hInt7 : (1 : Int) * 23885034912500000000 < (1221219894323151891061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1197334859410651891060 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G003082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G003082F01AtanShifted.lo = N3.frac (5858554653746886571269978616271188442957738990288280634586265726625471284387553260465835769094792599425198164603092552765292076093269919025223905302364481) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a3fdc61d40680299
  have hBridge24 : q11EdgeS001G003082F01AtanShifted.hi = N3.frac (5858554654019353638347501982900627285543600524792262074720222946603644102017373746942185627092328783777307454474030937215959141928509912502021936342023871) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3d215d6b1c8093e3
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((715 * 2 ^ 507 : Nat) : Int) - (5858554654019353638347501982900627285543600524792262074720222946603644102017373746942185627092328783777307454474030937215959141928509912502021936342023871 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) = (8863863405871381242282657689516876010555820516183929892460955463138435115187303927370603627567908603887702084388547628433133070763167413873056516539279884650415298600317 : Int) * 100000000000000000000 * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G003082F01AtanShifted.hi) = N3.frac (8863863405871381242282657689516876010555820516183929892460955463138435115187303927370603627567908603887702084388547628433133070763167413873056516539279884650415298600317) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt42 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt43 : ((314159265358979323847 : Int) * ((715 * 2 ^ 507 : Nat) : Int) - (5858554653746886571269978616271188442957738990288280634586265726625471284387553260465835769094792599425198164603092552765292076093269919025223905302364481 : Int) * 200000000000000000000) * (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) = (8863863405876578139189995391482259795084627148030782973442940414543912243507947821881199725194257390445218061945143852774771880205535186585203577842133593792360243634819 : Int) * 200000000000000000000 * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G003082F01AtanShifted.lo) = N3.frac (8863863405876578139189995391482259795084627148030782973442940414543912243507947821881199725194257390445218061945143852774771880205535186585203577842133593792360243634819) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G003082F01AtanPositive.lo = N3.frac (8863863405871381242282657689516876010555820516183929892460955463138435115187303927370603627567908603887702084388547628433133070763167413873056516539279884650415298600317) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2ba7302a419bd137
  have hBridge46 : q11EdgeS001G003082F01AtanPositive.hi = N3.frac (8863863405876578139189995391482259795084627148030782973442940414543912243507947821881199725194257390445218061945143852774771880205535186585203577842133593792360243634819) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_78f3eb737f51a8bb
  have hInt47 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (8863863405871381242282657689516876010555820516183929892460955463138435115187303927370603627567908603887702084388547628433133070763167413873056516539279884650415298600317 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) = (8863863405871381242282657689516876010555820516183929892460955463138435115187303927370603627567908603887702084388547628433133070763167413873056516539279884650415298600317 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G003082F01AtanShifted.hi) = q11EdgeS001G003082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt52 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt53 : (8863863405876578139189995391482259795084627148030782973442940414543912243507947821881199725194257390445218061945143852774771880205535186585203577842133593792360243634819 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) = (8863863405876578139189995391482259795084627148030782973442940414543912243507947821881199725194257390445218061945143852774771880205535186585203577842133593792360243634819 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G003082F01AtanShifted.lo) = q11EdgeS001G003082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G003082F01AtanValue_exact : atanI q11EdgeS001G003082F01AtanArgument = q11EdgeS001G003082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G003082F01AtanArgument q11EdgeS001G003082F01AtanMagnitude q11EdgeS001G003082F01AtanPositive q11EdgeS001G003082F01AtanValue
    q11EdgeS001G003082F01AtanMagnitude_exact q11EdgeS001G003082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082F01AtanArgument = N3.frac (1221219894323151891061) (23885034912500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (23885034912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23885034912499999999 rfl
  have hInt7 : (0 : Int) * 23885034912500000000 ≤ (1221219894323151891061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1221219894323151891061 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G003082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G003082F01AtanPositive.lo = N3.frac (8863863405871381242282657689516876010555820516183929892460955463138435115187303927370603627567908603887702084388547628433133070763167413873056516539279884650415298600317) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2ba7302a419bd137
  have hBridge10 : q11EdgeS001G003082F01AtanPositive.hi = N3.frac (8863863405876578139189995391482259795084627148030782973442940414543912243507947821881199725194257390445218061945143852774771880205535186585203577842133593792360243634819) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_78f3eb737f51a8bb
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1705606944439 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) ≤ (8863863405871381242282657689516876010555820516183929892460955463138435115187303927370603627567908603887702084388547628433133070763167413873056516539279884650415298600317 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4529845892298307583770336420280742741364860530573001858219912190486263359388178231092959255027205201618798193426199630520276035448143014522612589206041678447639099604992 rfl
  have hInt13 : (8863863405871381242282657689516876010555820516183929892460955463138435115187303927370603627567908603887702084388547628433133070763167413873056516539279884650415298600317 : Int) * 1099511627776 < ((1705606944439 : Int)+1) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1184202654200084596550539149132668864677373509760961336312688708412017071347520759975249036020210502392149021298423052027551939235226262902020948944358321552360900395007 rfl
  have hBridge14 : (rdn q11EdgeS001G003082F01AtanPositive.lo) = N3.frac (1705606944439) 1099511627776 := root129_rdn_cert (1705606944439 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((13637542724609375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt16 : ((1705606944441 : Int)-1) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) < (8863863405876578139189995391482259795084627148030782973442940414543912243507947821881199725194257390445218061945143852774771880205535186585203577842133593792360243634819 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4529845923770852329943740182690756080000018703862061115059727653357180646434025421244915099356569427988848770552538253404916695141183398093520103714780431907781601132543 rfl
  have hInt17 : (8863863405876578139189995391482259795084627148030782973442940414543912243507947821881199725194257390445218061945143852774771880205535186585203577842133593792360243634819 : Int) * 1099511627776 ≤ (1705606944441 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1184202622727539850377135386722655526042215336471902079472873245541099784301673569823293191690846276022098444172084429142911279542185879331113434435619568092218398867456 rfl
  have hBridge18 : (rup q11EdgeS001G003082F01AtanPositive.hi) = N3.frac (1705606944441) 1099511627776 := root129_rup_cert (1705606944441 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G003082F01AtanValue.lo = N3.frac (1705606944439) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G003082F01AtanValue.hi = N3.frac (1705606944441) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1705606944439 : Int) * 1099511627776 = (1705606944439 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G003082F01AtanPositive.lo) = q11EdgeS001G003082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1705606944441 : Int) * 1099511627776 = (1705606944441 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G003082F01AtanPositive.hi) = q11EdgeS001G003082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G003082F01 : EV := ⟨⟨((1684262443119 : Rat) / 1099511627776), ((421065610781 : Rat) / 274877906944)⟩, ⟨((1497621634165 : Rat) / 1099511627776), ((748810817083 : Rat) / 549755813888)⟩, ⟨((1705606944439 : Rat) / 1099511627776), ((1705606944441 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G003082F01AtU_exact : edge q11EdgeS001G003082F01U q11EdgeS001G003082Y = q11EdgeS001G003082F01 := by
  refine q11Edge082_exact q11EdgeS001G003082F01U q11EdgeS001G003082Y q11EdgeS001G003082F01LogArgument q11EdgeS001G003082F01AtanArgument q11EdgeS001G003082F01LogValue q11EdgeS001G003082F01AtanValue q11EdgeS001G003082F01
    q11EdgeS001G003082F01LogArgument_exact q11EdgeS001G003082F01AtanArgument_exact q11EdgeS001G003082F01LogValue_exact q11EdgeS001G003082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082F01U = N3.frac (1221219894323151891061) (312848121442548445000) := rfl
  have hBridge5 : q11EdgeS001G003082Y = N3.frac (4777006982500000) (62569624288509689) := rfl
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
  have hInt17 : 0 < (312848121442548445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312848121442548444999 rfl
  have hInt18 : (0 : Int) * 312848121442548445000 ≤ (1221219894323151891061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1221219894323151891061 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G003082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62569624288509689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62569624288509688 rfl
  have hInt22 : (0 : Int) * 62569624288509689 ≤ (4777006982500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4777006982500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G003082F01LogValue.lo = N3.frac (1497621634165) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G003082F01LogValue.hi = N3.frac (748810817083) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1497621634165 : Int) * (1099511627776 : Int) = (1497621634165 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082F01LogValue.lo) = N3.frac (1497621634165) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (748810817083 : Int) * (549755813888 : Int) = (748810817083 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082F01LogValue.hi) = N3.frac (748810817083) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G003082F01AtanValue.lo = N3.frac (1705606944439) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G003082F01AtanValue.hi = N3.frac (1705606944441) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1497621634165 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (398110006389 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082F01LogValue.lo) - (1 : Rat)) = N3.frac (398110006389) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (343980147253960170027687608320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1221219894323151891061 : Int) * (398110006389 : Int) * (343980147253960170027687608320000 : Int) = (486179859931363904180912141988729 : Int) * 312848121442548445000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G003082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082F01LogValue.lo) - (1 : Rat))) = N3.frac (486179859931363904180912141988729) (343980147253960170027687608320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62569624288509689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2149875920337251062673047552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4777006982500000 : Int) * (1705606944439 : Int) * (2149875920337251062673047552 : Int) = (254615508843299767041171875 : Int) * 62569624288509689 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G003082Y * q11EdgeS001G003082F01AtanValue.lo) = N3.frac (254615508843299767041171875) (2149875920337251062673047552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (343980147253960170027687608320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2149875920337251062673047552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (26460011327227705386745200640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((486179859931363904180912141988729 : Int) * 2149875920337251062673047552 + (254615508843299767041171875 : Int) * 343980147253960170027687608320000) * (26460011327227705386745200640000 : Int) = (40532180103560912839038433999133 : Int) * 343980147253960170027687608320000 * 2149875920337251062673047552 := rfl
  have hBridge57 : ((q11EdgeS001G003082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082F01AtanValue.lo)) = N3.frac (40532180103560912839038433999133) (26460011327227705386745200640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((748810817083 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (199055003195 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082F01LogValue.hi) - (1 : Rat)) = N3.frac (199055003195) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2023412630905648058986397696000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1221219894323151891061 : Int) * (199055003195 : Int) * (2023412630905648058986397696000 : Int) = (2859881529015206612207266434587 : Int) * 312848121442548445000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS001G003082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082F01LogValue.hi) - (1 : Rat))) = N3.frac (2859881529015206612207266434587) (2023412630905648058986397696000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62569624288509689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2149875920337251062673047552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4777006982500000 : Int) * (1705606944441 : Int) * (2149875920337251062673047552 : Int) = (254615508843598329977578125 : Int) * 62569624288509689 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G003082Y * q11EdgeS001G003082F01AtanValue.hi) = N3.frac (254615508843598329977578125) (2149875920337251062673047552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2023412630905648058986397696000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2149875920337251062673047552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2646001132722770538674520064000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((2859881529015206612207266434587 : Int) * 2149875920337251062673047552 + (254615508843598329977578125 : Int) * 2023412630905648058986397696000) * (2646001132722770538674520064000 : Int) = (4053218010365852745166521491383 : Int) * 2023412630905648058986397696000 * 2149875920337251062673047552 := rfl
  have hBridge77 : ((q11EdgeS001G003082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082F01AtanValue.hi)) = N3.frac (4053218010365852745166521491383) (2646001132722770538674520064000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (26460011327227705386745200640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1684262443119 : Int) * 26460011327227705386745200640000 ≤ (40532180103560912839038433999133 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23310689715777655538423806558208 rfl
  have hInt80 : (40532180103560912839038433999133 : Int) * 1099511627776 < ((1684262443119 : Int)+1) * 26460011327227705386745200640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3149321611450049848321394081791 rfl
  have hBridge81 : (rdn ((q11EdgeS001G003082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082F01AtanValue.lo))) = N3.frac (1684262443119) 1099511627776 := root129_rdn_cert (1684262443119 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2646001132722770538674520064000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1684262443124 : Int)-1) * 2646001132722770538674520064000 < (4053218010365852745166521491383 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2479904603086240068087167582207 rfl
  have hInt84 : (4053218010365852745166521491383 : Int) * 1099511627776 ≤ (1684262443124 : Int) * 2646001132722770538674520064000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 166096529636530470587352481792 rfl
  have hBridge85 : (rup ((q11EdgeS001G003082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082F01AtanValue.hi))) = N3.frac (1684262443124) 1099511627776 := root129_rup_cert (1684262443124 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G003082F01.g.lo = N3.frac (1684262443119) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1684262443119 : Int) * 1099511627776 = (1684262443119 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G003082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082F01AtanValue.lo))) = q11EdgeS001G003082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G003082F01.g.hi = N3.frac (421065610781) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1684262443124 : Int) * 274877906944 = (421065610781 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G003082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082F01AtanValue.hi))) = q11EdgeS001G003082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G003082F01.l.lo = N3.frac (1497621634165) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1497621634165 : Int) * 1099511627776 = (1497621634165 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082F01LogValue.lo) = q11EdgeS001G003082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G003082F01.l.hi = N3.frac (748810817083) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (748810817083 : Int) * 549755813888 = (748810817083 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082F01LogValue.hi) = q11EdgeS001G003082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G003082F01.a.lo = N3.frac (1705606944439) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1705606944439 : Int) * 1099511627776 = (1705606944439 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G003082F01AtanValue.lo = q11EdgeS001G003082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G003082F01.a.hi = N3.frac (1705606944441) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1705606944441 : Int) * 1099511627776 = (1705606944441 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G003082F01AtanValue.hi = q11EdgeS001G003082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G003082F01_exact : edge (q11EdgeS001G003082X + frequencyEdge 1) q11EdgeS001G003082Y = q11EdgeS001G003082F01 := by
  rw [q11EdgeS001G003082F01U_exact]
  exact q11EdgeS001G003082F01AtU_exact

end Li2Lean.P0.Q11Data
end
