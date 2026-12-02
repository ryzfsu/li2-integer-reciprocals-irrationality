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
def q11EdgeS001G003082P01U : Rat := ((317314833309186778343 : Rat) / 156424060721274222500)
def q11EdgeS001G003082P01LogArgument : Rat := ((100831327161229826937694649840123413825649 : Rat) / 24468486772532885033823204042979506250000)
def q11EdgeS001G003082P01AtanArgument : Rat := ((317314833309186778343 : Rat) / 11942517456250000000)
theorem q11EdgeS001G003082P01U_exact : q11EdgeS001G003082X - pinnedEdge 1 = q11EdgeS001G003082P01U := by
  have hBridge1 : q11EdgeS001G003082X = N3.frac (751947712159329223561) (312848121442548445000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (156424060721274222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751947712159329223561 : Int) * 32 - (12 : Int) * 312848121442548445000) * (156424060721274222500 : Int) = (317314833309186778343 : Int) * 312848121442548445000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G003082X - pinnedEdge 1) = N3.frac (317314833309186778343) (156424060721274222500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G003082P01U = N3.frac (317314833309186778343) (156424060721274222500) := rfl
  have hInt9 : (156424060721274222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (156424060721274222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (317314833309186778343 : Int) * 156424060721274222500 = (317314833309186778343 : Int) * 156424060721274222500 := rfl
  have hBridge12 : (q11EdgeS001G003082X - pinnedEdge 1) = q11EdgeS001G003082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G003082P01LogArgument_exact : q11EdgeS001G003082P01U ^ 2 + q11EdgeS001G003082Y ^ 2 = q11EdgeS001G003082P01LogArgument := by
  have hBridge1 : q11EdgeS001G003082P01U = N3.frac (317314833309186778343) (156424060721274222500) := rfl
  have hInt2 : (156424060721274222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (156424060721274222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24468486772532885033823204042979506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (317314833309186778343 : Int) * (317314833309186778343 : Int) * (24468486772532885033823204042979506250000 : Int) = (100688703438036990967030587340123413825649 : Int) * 156424060721274222500 * 156424060721274222500 := rfl
  have hBridge6 : (q11EdgeS001G003082P01U * q11EdgeS001G003082P01U) = N3.frac (100688703438036990967030587340123413825649) (24468486772532885033823204042979506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P01U ^ 2) = (q11EdgeS001G003082P01U * q11EdgeS001G003082P01U) := pow_two q11EdgeS001G003082P01U
  have hBridge8 : (q11EdgeS001G003082P01U ^ 2) = N3.frac (100688703438036990967030587340123413825649) (24468486772532885033823204042979506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082Y = N3.frac (4777006982500000) (62569624288509689) := rfl
  have hInt10 : (62569624288509689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62569624288509689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3914957883605261605411712646876721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4777006982500000 : Int) * (4777006982500000 : Int) * (3914957883605261605411712646876721 : Int) = (22819795710853755306250000000000 : Int) * 62569624288509689 * 62569624288509689 := rfl
  have hBridge14 : (q11EdgeS001G003082Y * q11EdgeS001G003082Y) = N3.frac (22819795710853755306250000000000) (3914957883605261605411712646876721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G003082Y ^ 2) = (q11EdgeS001G003082Y * q11EdgeS001G003082Y) := pow_two q11EdgeS001G003082Y
  have hBridge16 : (q11EdgeS001G003082Y ^ 2) = N3.frac (22819795710853755306250000000000) (3914957883605261605411712646876721) := hBridge15.trans hBridge14
  have hInt17 : (24468486772532885033823204042979506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3914957883605261605411712646876721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24468486772532885033823204042979506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((100688703438036990967030587340123413825649 : Int) * 3914957883605261605411712646876721 + (22819795710853755306250000000000 : Int) * 24468486772532885033823204042979506250000) * (24468486772532885033823204042979506250000 : Int) = (100831327161229826937694649840123413825649 : Int) * 24468486772532885033823204042979506250000 * 3914957883605261605411712646876721 := rfl
  have hBridge21 : ((q11EdgeS001G003082P01U ^ 2) + (q11EdgeS001G003082Y ^ 2)) = N3.frac (100831327161229826937694649840123413825649) (24468486772532885033823204042979506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G003082P01LogArgument = N3.frac (100831327161229826937694649840123413825649) (24468486772532885033823204042979506250000) := rfl
  have hInt23 : (24468486772532885033823204042979506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24468486772532885033823204042979506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (100831327161229826937694649840123413825649 : Int) * 24468486772532885033823204042979506250000 = (100831327161229826937694649840123413825649 : Int) * 24468486772532885033823204042979506250000 := rfl
  have hBridge26 : ((q11EdgeS001G003082P01U ^ 2) + (q11EdgeS001G003082Y ^ 2)) = q11EdgeS001G003082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G003082P01AtanArgument_exact : q11EdgeS001G003082P01U / q11EdgeS001G003082Y = q11EdgeS001G003082P01AtanArgument := by
  have hBridge1 : q11EdgeS001G003082P01U = N3.frac (317314833309186778343) (156424060721274222500) := rfl
  have hBridge2 : q11EdgeS001G003082Y = N3.frac (4777006982500000) (62569624288509689) := rfl
  have hInt3 : (156424060721274222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62569624288509689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11942517456250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4777006982500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (317314833309186778343 : Int) * 62569624288509689 * (11942517456250000000 : Int) = (317314833309186778343 : Int) * 156424060721274222500 * (4777006982500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G003082P01U / q11EdgeS001G003082Y) = N3.frac (317314833309186778343) (11942517456250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G003082P01AtanArgument = N3.frac (317314833309186778343) (11942517456250000000) := rfl
  have hInt10 : (11942517456250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (11942517456250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (317314833309186778343 : Int) * 11942517456250000000 = (317314833309186778343 : Int) * 11942517456250000000 := rfl
  have hBridge13 : (q11EdgeS001G003082P01U / q11EdgeS001G003082Y) = q11EdgeS001G003082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G003082P01LogK : Int := 2
def q11EdgeS001G003082P01LogDown : Rat := ((1132734705751 : Rat) / 1099511627776)
def q11EdgeS001G003082P01LogUp : Rat := ((141591838219 : Rat) / 137438953472)
def q11EdgeS001G003082P01LogY : Rat := ((33223077975 : Rat) / 2232246333527)
theorem q11EdgeS001G003082P01LogK_exact : logRed q11EdgeS001G003082P01LogArgument = q11EdgeS001G003082P01LogK := by
  have hBridge1 : q11EdgeS001G003082P01LogArgument = N3.frac (100831327161229826937694649840123413825649) (24468486772532885033823204042979506250000) := rfl
  have hInt2 : (24468486772532885033823204042979506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (4609225215805854037823883500412407376849 : Int) * 100831327161229826937694649840123413825649 + (-18993994194051282446212719469849246719668 : Int) * 24468486772532885033823204042979506250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G003082P01LogArgument.num = (100831327161229826937694649840123413825649 : Int) ∧ q11EdgeS001G003082P01LogArgument.den = (24468486772532885033823204042979506250000 : Nat) := N3.canonical hInt2 (4609225215805854037823883500412407376849) (-18993994194051282446212719469849246719668) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 100831327161229826937694649840123413825649 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (100831327161229826937694649840123413825649 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 100831327161229826937694649840123413825649 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 24468486772532885033823204042979506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (24468486772532885033823204042979506250000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 24468486772532885033823204042979506250000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (24468486772532885033823204042979506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (100831327161229826937694649840123413825649 : Int) * 1 * (97873947090131540135292816171918025000000 : Int) = (100831327161229826937694649840123413825649 : Int) * 24468486772532885033823204042979506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G003082P01LogArgument / pow2z (2 : Int)) = N3.frac (100831327161229826937694649840123413825649) (97873947090131540135292816171918025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (97873947090131540135292816171918025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97873947090131540135292816171918024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (100831327161229826937694649840123413825649 : Int) * 3 ≤ (4 : Int) * 97873947090131540135292816171918025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89001806876836679728087315167301858523053 rfl
  have hBridge42 : (q11EdgeS001G003082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (97873947090131540135292816171918025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97873947090131540135292816171918024999999 rfl
  have hInt45 : (2 : Int) * 97873947090131540135292816171918025000000 ≤ (100831327161229826937694649840123413825649 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 106746087303426400542498317176534191476947 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G003082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 134 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G003082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G003082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 100831327161229826937694649840123413825649 : Int) - (Nat.log2 24468486772532885033823204042979506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G003082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G003082P01LogDown_exact : rdn (q11EdgeS001G003082P01LogArgument / pow2z q11EdgeS001G003082P01LogK) = q11EdgeS001G003082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G003082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G003082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G003082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P01LogArgument = N3.frac (100831327161229826937694649840123413825649) (24468486772532885033823204042979506250000) := rfl
  have hInt10 : (24468486772532885033823204042979506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (100831327161229826937694649840123413825649 : Int) * 1 * (97873947090131540135292816171918025000000 : Int) = (100831327161229826937694649840123413825649 : Int) * 24468486772532885033823204042979506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082P01LogArgument / pow2z q11EdgeS001G003082P01LogK) = N3.frac (100831327161229826937694649840123413825649) (97873947090131540135292816171918025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (97873947090131540135292816171918025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1132734705751 : Int) * 97873947090131540135292816171918025000000 ≤ (100831327161229826937694649840123413825649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29115423272062921838734614501333674626624 rfl
  have hInt18 : (100831327161229826937694649840123413825649 : Int) * 1099511627776 < ((1132734705751 : Int)+1) * 97873947090131540135292816171918025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68758523818068618296558201670584350373375 rfl
  have hBridge19 : (rdn (q11EdgeS001G003082P01LogArgument / pow2z q11EdgeS001G003082P01LogK)) = N3.frac (1132734705751) 1099511627776 := root129_rdn_cert (1132734705751 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G003082P01LogDown = N3.frac (1132734705751) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1132734705751 : Int) * 1099511627776 = (1132734705751 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G003082P01LogArgument / pow2z q11EdgeS001G003082P01LogK)) = q11EdgeS001G003082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G003082P01LogUp_exact : rup (q11EdgeS001G003082P01LogArgument / pow2z q11EdgeS001G003082P01LogK) = q11EdgeS001G003082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G003082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G003082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G003082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P01LogArgument = N3.frac (100831327161229826937694649840123413825649) (24468486772532885033823204042979506250000) := rfl
  have hInt10 : (24468486772532885033823204042979506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (100831327161229826937694649840123413825649 : Int) * 1 * (97873947090131540135292816171918025000000 : Int) = (100831327161229826937694649840123413825649 : Int) * 24468486772532885033823204042979506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082P01LogArgument / pow2z q11EdgeS001G003082P01LogK) = N3.frac (100831327161229826937694649840123413825649) (97873947090131540135292816171918025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (97873947090131540135292816171918025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1132734705752 : Int)-1) * 97873947090131540135292816171918025000000 < (100831327161229826937694649840123413825649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29115423272062921838734614501333674626623 rfl
  have hInt18 : (100831327161229826937694649840123413825649 : Int) * 1099511627776 ≤ (1132734705752 : Int) * 97873947090131540135292816171918025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 68758523818068618296558201670584350373376 rfl
  have hBridge19 : (rup (q11EdgeS001G003082P01LogArgument / pow2z q11EdgeS001G003082P01LogK)) = N3.frac (1132734705752) 1099511627776 := root129_rup_cert (1132734705752 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G003082P01LogUp = N3.frac (141591838219) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1132734705752 : Int) * 137438953472 = (141591838219 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G003082P01LogArgument / pow2z q11EdgeS001G003082P01LogK)) = q11EdgeS001G003082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G003082P01LogY_exact : logCoordinate q11EdgeS001G003082P01LogDown = q11EdgeS001G003082P01LogY := by
  have hBridge1 : q11EdgeS001G003082P01LogDown = N3.frac (1132734705751) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1132734705751 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (33223077975 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G003082P01LogDown - (1 : Rat)) = N3.frac (33223077975) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1132734705751 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2232246333527 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G003082P01LogDown + (1 : Rat)) = N3.frac (2232246333527) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2232246333527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2232246333527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33223077975 : Int) * 1099511627776 * (2232246333527 : Int) = (33223077975 : Int) * 1099511627776 * (2232246333527 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G003082P01LogDown - (1 : Rat)) / (q11EdgeS001G003082P01LogDown + (1 : Rat))) = N3.frac (33223077975) (2232246333527) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G003082P01LogDown = ((q11EdgeS001G003082P01LogDown - (1 : Rat)) / (q11EdgeS001G003082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G003082P01LogDown = N3.frac (33223077975) (2232246333527) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G003082P01LogY = N3.frac (33223077975) (2232246333527) := rfl
  have hInt23 : (2232246333527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2232246333527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33223077975 : Int) * 2232246333527 = (33223077975 : Int) * 2232246333527 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G003082P01LogDown = q11EdgeS001G003082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G003082P01LogH0 : Rat := ((33794493231335218585364282954866599419809141433885243203913095637464839756326926316520931978676490049470005481018758919021764 : Rat) / 33791997798795821440568052636938794801189473476422300028897178273818929190110808917922129902473735215566592467866959034886139)
def q11EdgeS001G003082P01LogH1 : Rat := ((6782461817521722884830151133361316670484506427449401381709742042831082531329625525633621296339349291 : Rat) / 20344681081052431470939073953415064095993278253008954951249523782537817836676216081077984211762635873)
def q11EdgeS001G003082P01LogH2 : Rat := ((1361175477668121970846428737771096965588783593737071525088975396270867705504 : Rat) / 6804800532201776719235390808774435304530384780934926928054418626434384261895)
def q11EdgeS001G003082P01LogH3 : Rat := ((39024554016403484642388025384558182522039915342193 : Rat) / 273124813892584493223499604958027540106789962687851)
def q11EdgeS001G003082P01LogH4 : Rat := ((54822094585183276137762644 : Rat) / 493309445660928717901713171)
def q11EdgeS001G003082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G003082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G003082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G003082P01LogP1 : Rat := ((1103772910132930100625 : Rat) / 4982923693544734524259729)
def q11EdgeS001G003082P01LogP2 : Rat := ((1218314637143317388004568549152172625390625 : Rat) / 24829528535689499383954509541638867282435451153441)
def q11EdgeS001G003082P01LogP3 : Rat := ((1344742692497224207719773263725931076748258608499296211181640625 : Rat) / 123723646040032303986098014704989732809643359653362307782807611389716077489)
def q11EdgeS001G003082P01LogP4 : Rat := ((1484290555077653112105688046308343748791131422189779526589267936824525488433837890625 : Rat) / 616505487304619135483002241012577699878584189485119847007561326743570237475036850941757097326140481)
def q11EdgeS001G003082P01LogP5 : Rat := ((1638319705460883344362661055307028854514123906366746342381145395714578907624958907148805313205718994140625 : Rat) / 3071999799890529221869822966994435891017224861492936366263379843074448108191891719811102718406703201415144769806087184989649)
def q11EdgeS001G003082P01LogP6 : Rat := ((1808332909024684103480542073327425242775753216131332113918942852007558649848916499544145010869318604937841472685337066650390625 : Rat) / 15307540589439201215483344747761247268676304628578077671859454715203760188129980211177755189348882846071675407272992478080358572788558611412252545121)
theorem q11EdgeS001G003082P01LogH6_exact : hsum (q11EdgeS001G003082P01LogY ^ 2) 6 0 = q11EdgeS001G003082P01LogH6 := by
  have hBridge1 : q11EdgeS001G003082P01LogY = N3.frac (33223077975) (2232246333527) := rfl
  have hInt2 : (2232246333527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2232246333527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4982923693544734524259729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (33223077975 : Int) * (33223077975 : Int) * (4982923693544734524259729 : Int) = (1103772910132930100625 : Int) * 2232246333527 * 2232246333527 := rfl
  have hBridge6 : (q11EdgeS001G003082P01LogY * q11EdgeS001G003082P01LogY) = N3.frac (1103772910132930100625) (4982923693544734524259729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P01LogY ^ 2) = (q11EdgeS001G003082P01LogY * q11EdgeS001G003082P01LogY) := pow_two q11EdgeS001G003082P01LogY
  have hBridge8 : (q11EdgeS001G003082P01LogY ^ 2) = N3.frac (1103772910132930100625) (4982923693544734524259729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G003082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G003082P01LogH5_exact : hsum (q11EdgeS001G003082P01LogY ^ 2) 5 1 = q11EdgeS001G003082P01LogH5 := by
  have hBridge1 : q11EdgeS001G003082P01LogY = N3.frac (33223077975) (2232246333527) := rfl
  have hInt2 : (2232246333527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2232246333527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4982923693544734524259729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (33223077975 : Int) * (33223077975 : Int) * (4982923693544734524259729 : Int) = (1103772910132930100625 : Int) * 2232246333527 * 2232246333527 := rfl
  have hBridge6 : (q11EdgeS001G003082P01LogY * q11EdgeS001G003082P01LogY) = N3.frac (1103772910132930100625) (4982923693544734524259729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P01LogY ^ 2) = (q11EdgeS001G003082P01LogY * q11EdgeS001G003082P01LogY) := pow_two q11EdgeS001G003082P01LogY
  have hBridge8 : (q11EdgeS001G003082P01LogY ^ 2) = N3.frac (1103772910132930100625) (4982923693544734524259729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4982923693544734524259729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1103772910132930100625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4982923693544734524259729 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G003082P01LogY ^ 2) * q11EdgeS001G003082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G003082P01LogY ^ 2) * q11EdgeS001G003082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G003082P01LogY ^ 2) * q11EdgeS001G003082P01LogH6)) = q11EdgeS001G003082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082P01LogY ^ 2) 5 0 q11EdgeS001G003082P01LogH6 q11EdgeS001G003082P01LogH5 q11EdgeS001G003082P01LogH6_exact hBridge32
theorem q11EdgeS001G003082P01LogH4_exact : hsum (q11EdgeS001G003082P01LogY ^ 2) 4 2 = q11EdgeS001G003082P01LogH4 := by
  have hBridge1 : q11EdgeS001G003082P01LogY = N3.frac (33223077975) (2232246333527) := rfl
  have hInt2 : (2232246333527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2232246333527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4982923693544734524259729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (33223077975 : Int) * (33223077975 : Int) * (4982923693544734524259729 : Int) = (1103772910132930100625 : Int) * 2232246333527 * 2232246333527 := rfl
  have hBridge6 : (q11EdgeS001G003082P01LogY * q11EdgeS001G003082P01LogY) = N3.frac (1103772910132930100625) (4982923693544734524259729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P01LogY ^ 2) = (q11EdgeS001G003082P01LogY * q11EdgeS001G003082P01LogY) := pow_two q11EdgeS001G003082P01LogY
  have hBridge8 : (q11EdgeS001G003082P01LogY ^ 2) = N3.frac (1103772910132930100625) (4982923693544734524259729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P01LogH4 = N3.frac (54822094585183276137762644) (493309445660928717901713171) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4982923693544734524259729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54812160628992079766857019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1103772910132930100625 : Int) * (1 : Int) * (54812160628992079766857019 : Int) = (1103772910132930100625 : Int) * 4982923693544734524259729 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G003082P01LogY ^ 2) * q11EdgeS001G003082P01LogH5) = N3.frac (1103772910132930100625) (54812160628992079766857019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54812160628992079766857019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (493309445660928717901713171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54812160628992079766857019 + (1103772910132930100625 : Int) * 9) * (493309445660928717901713171 : Int) = (54822094585183276137762644 : Int) * 9 * 54812160628992079766857019 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G003082P01LogY ^ 2) * q11EdgeS001G003082P01LogH5)) = N3.frac (54822094585183276137762644) (493309445660928717901713171) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (493309445660928717901713171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (493309445660928717901713171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54822094585183276137762644 : Int) * 493309445660928717901713171 = (54822094585183276137762644 : Int) * 493309445660928717901713171 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G003082P01LogY ^ 2) * q11EdgeS001G003082P01LogH5)) = q11EdgeS001G003082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082P01LogY ^ 2) 4 1 q11EdgeS001G003082P01LogH5 q11EdgeS001G003082P01LogH4 q11EdgeS001G003082P01LogH5_exact hBridge32
theorem q11EdgeS001G003082P01LogH3_exact : hsum (q11EdgeS001G003082P01LogY ^ 2) 3 3 = q11EdgeS001G003082P01LogH3 := by
  have hBridge1 : q11EdgeS001G003082P01LogY = N3.frac (33223077975) (2232246333527) := rfl
  have hInt2 : (2232246333527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2232246333527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4982923693544734524259729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (33223077975 : Int) * (33223077975 : Int) * (4982923693544734524259729 : Int) = (1103772910132930100625 : Int) * 2232246333527 * 2232246333527 := rfl
  have hBridge6 : (q11EdgeS001G003082P01LogY * q11EdgeS001G003082P01LogY) = N3.frac (1103772910132930100625) (4982923693544734524259729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P01LogY ^ 2) = (q11EdgeS001G003082P01LogY * q11EdgeS001G003082P01LogY) := pow_two q11EdgeS001G003082P01LogY
  have hBridge8 : (q11EdgeS001G003082P01LogY ^ 2) = N3.frac (1103772910132930100625) (4982923693544734524259729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P01LogH3 = N3.frac (39024554016403484642388025384558182522039915342193) (273124813892584493223499604958027540106789962687851) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082P01LogH4 = N3.frac (54822094585183276137762644) (493309445660928717901713171) := rfl
  have hInt19 : (4982923693544734524259729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (493309445660928717901713171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (273124813892584493223499604958027540106789962687851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1103772910132930100625 : Int) * (54822094585183276137762644 : Int) * (273124813892584493223499604958027540106789962687851 : Int) = (6723460319985610459510390554248221069920672500 : Int) * 4982923693544734524259729 * 493309445660928717901713171 := rfl
  have hBridge23 : ((q11EdgeS001G003082P01LogY ^ 2) * q11EdgeS001G003082P01LogH4) = N3.frac (6723460319985610459510390554248221069920672500) (273124813892584493223499604958027540106789962687851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (273124813892584493223499604958027540106789962687851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (273124813892584493223499604958027540106789962687851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 273124813892584493223499604958027540106789962687851 + (6723460319985610459510390554248221069920672500 : Int) * 7) * (273124813892584493223499604958027540106789962687851 : Int) = (39024554016403484642388025384558182522039915342193 : Int) * 7 * 273124813892584493223499604958027540106789962687851 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G003082P01LogY ^ 2) * q11EdgeS001G003082P01LogH4)) = N3.frac (39024554016403484642388025384558182522039915342193) (273124813892584493223499604958027540106789962687851) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (273124813892584493223499604958027540106789962687851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (273124813892584493223499604958027540106789962687851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39024554016403484642388025384558182522039915342193 : Int) * 273124813892584493223499604958027540106789962687851 = (39024554016403484642388025384558182522039915342193 : Int) * 273124813892584493223499604958027540106789962687851 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G003082P01LogY ^ 2) * q11EdgeS001G003082P01LogH4)) = q11EdgeS001G003082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082P01LogY ^ 2) 3 2 q11EdgeS001G003082P01LogH4 q11EdgeS001G003082P01LogH3 q11EdgeS001G003082P01LogH4_exact hBridge32
theorem q11EdgeS001G003082P01LogH2_exact : hsum (q11EdgeS001G003082P01LogY ^ 2) 2 4 = q11EdgeS001G003082P01LogH2 := by
  have hBridge1 : q11EdgeS001G003082P01LogY = N3.frac (33223077975) (2232246333527) := rfl
  have hInt2 : (2232246333527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2232246333527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4982923693544734524259729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (33223077975 : Int) * (33223077975 : Int) * (4982923693544734524259729 : Int) = (1103772910132930100625 : Int) * 2232246333527 * 2232246333527 := rfl
  have hBridge6 : (q11EdgeS001G003082P01LogY * q11EdgeS001G003082P01LogY) = N3.frac (1103772910132930100625) (4982923693544734524259729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P01LogY ^ 2) = (q11EdgeS001G003082P01LogY * q11EdgeS001G003082P01LogY) := pow_two q11EdgeS001G003082P01LogY
  have hBridge8 : (q11EdgeS001G003082P01LogY ^ 2) = N3.frac (1103772910132930100625) (4982923693544734524259729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P01LogH2 = N3.frac (1361175477668121970846428737771096965588783593737071525088975396270867705504) (6804800532201776719235390808774435304530384780934926928054418626434384261895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082P01LogH3 = N3.frac (39024554016403484642388025384558182522039915342193) (273124813892584493223499604958027540106789962687851) := rfl
  have hInt19 : (4982923693544734524259729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (273124813892584493223499604958027540106789962687851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1360960106440355343847078161754887060906076956186985385610883725286876852379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1103772910132930100625 : Int) * (39024554016403484642388025384558182522039915342193 : Int) * (1360960106440355343847078161754887060906076956186985385610883725286876852379 : Int) = (43074245553325399870115203241980936541327510017227895618334196798170625 : Int) * 4982923693544734524259729 * 273124813892584493223499604958027540106789962687851 := rfl
  have hBridge23 : ((q11EdgeS001G003082P01LogY ^ 2) * q11EdgeS001G003082P01LogH3) = N3.frac (43074245553325399870115203241980936541327510017227895618334196798170625) (1360960106440355343847078161754887060906076956186985385610883725286876852379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1360960106440355343847078161754887060906076956186985385610883725286876852379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6804800532201776719235390808774435304530384780934926928054418626434384261895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1360960106440355343847078161754887060906076956186985385610883725286876852379 + (43074245553325399870115203241980936541327510017227895618334196798170625 : Int) * 5) * (6804800532201776719235390808774435304530384780934926928054418626434384261895 : Int) = (1361175477668121970846428737771096965588783593737071525088975396270867705504 : Int) * 5 * 1360960106440355343847078161754887060906076956186985385610883725286876852379 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G003082P01LogY ^ 2) * q11EdgeS001G003082P01LogH3)) = N3.frac (1361175477668121970846428737771096965588783593737071525088975396270867705504) (6804800532201776719235390808774435304530384780934926928054418626434384261895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6804800532201776719235390808774435304530384780934926928054418626434384261895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6804800532201776719235390808774435304530384780934926928054418626434384261895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1361175477668121970846428737771096965588783593737071525088975396270867705504 : Int) * 6804800532201776719235390808774435304530384780934926928054418626434384261895 = (1361175477668121970846428737771096965588783593737071525088975396270867705504 : Int) * 6804800532201776719235390808774435304530384780934926928054418626434384261895 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G003082P01LogY ^ 2) * q11EdgeS001G003082P01LogH3)) = q11EdgeS001G003082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082P01LogY ^ 2) 2 3 q11EdgeS001G003082P01LogH3 q11EdgeS001G003082P01LogH2 q11EdgeS001G003082P01LogH3_exact hBridge32
theorem q11EdgeS001G003082P01LogH1_exact : hsum (q11EdgeS001G003082P01LogY ^ 2) 1 5 = q11EdgeS001G003082P01LogH1 := by
  have hBridge1 : q11EdgeS001G003082P01LogY = N3.frac (33223077975) (2232246333527) := rfl
  have hInt2 : (2232246333527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2232246333527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4982923693544734524259729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (33223077975 : Int) * (33223077975 : Int) * (4982923693544734524259729 : Int) = (1103772910132930100625 : Int) * 2232246333527 * 2232246333527 := rfl
  have hBridge6 : (q11EdgeS001G003082P01LogY * q11EdgeS001G003082P01LogY) = N3.frac (1103772910132930100625) (4982923693544734524259729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P01LogY ^ 2) = (q11EdgeS001G003082P01LogY * q11EdgeS001G003082P01LogY) := pow_two q11EdgeS001G003082P01LogY
  have hBridge8 : (q11EdgeS001G003082P01LogY ^ 2) = N3.frac (1103772910132930100625) (4982923693544734524259729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P01LogH1 = N3.frac (6782461817521722884830151133361316670484506427449401381709742042831082531329625525633621296339349291) (20344681081052431470939073953415064095993278253008954951249523782537817836676216081077984211762635873) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082P01LogH2 = N3.frac (1361175477668121970846428737771096965588783593737071525088975396270867705504) (6804800532201776719235390808774435304530384780934926928054418626434384261895) := rfl
  have hInt19 : (4982923693544734524259729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6804800532201776719235390808774435304530384780934926928054418626434384261895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6781560360350810490313024651138354698664426084336318317083174594179272612225405360359328070587545291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1103772910132930100625 : Int) * (1361175477668121970846428737771096965588783593737071525088975396270867705504 : Int) * (6781560360350810490313024651138354698664426084336318317083174594179272612225405360359328070587545291 : Int) = (300485723637464839042160740987323940026781037694354875522482883936639701406721758097741917268000 : Int) * 4982923693544734524259729 * 6804800532201776719235390808774435304530384780934926928054418626434384261895 := rfl
  have hBridge23 : ((q11EdgeS001G003082P01LogY ^ 2) * q11EdgeS001G003082P01LogH2) = N3.frac (300485723637464839042160740987323940026781037694354875522482883936639701406721758097741917268000) (6781560360350810490313024651138354698664426084336318317083174594179272612225405360359328070587545291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6781560360350810490313024651138354698664426084336318317083174594179272612225405360359328070587545291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20344681081052431470939073953415064095993278253008954951249523782537817836676216081077984211762635873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6781560360350810490313024651138354698664426084336318317083174594179272612225405360359328070587545291 + (300485723637464839042160740987323940026781037694354875522482883936639701406721758097741917268000 : Int) * 3) * (20344681081052431470939073953415064095993278253008954951249523782537817836676216081077984211762635873 : Int) = (6782461817521722884830151133361316670484506427449401381709742042831082531329625525633621296339349291 : Int) * 3 * 6781560360350810490313024651138354698664426084336318317083174594179272612225405360359328070587545291 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G003082P01LogY ^ 2) * q11EdgeS001G003082P01LogH2)) = N3.frac (6782461817521722884830151133361316670484506427449401381709742042831082531329625525633621296339349291) (20344681081052431470939073953415064095993278253008954951249523782537817836676216081077984211762635873) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20344681081052431470939073953415064095993278253008954951249523782537817836676216081077984211762635873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20344681081052431470939073953415064095993278253008954951249523782537817836676216081077984211762635873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6782461817521722884830151133361316670484506427449401381709742042831082531329625525633621296339349291 : Int) * 20344681081052431470939073953415064095993278253008954951249523782537817836676216081077984211762635873 = (6782461817521722884830151133361316670484506427449401381709742042831082531329625525633621296339349291 : Int) * 20344681081052431470939073953415064095993278253008954951249523782537817836676216081077984211762635873 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G003082P01LogY ^ 2) * q11EdgeS001G003082P01LogH2)) = q11EdgeS001G003082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082P01LogY ^ 2) 1 4 q11EdgeS001G003082P01LogH2 q11EdgeS001G003082P01LogH1 q11EdgeS001G003082P01LogH2_exact hBridge32
theorem q11EdgeS001G003082P01LogH0_exact : hsum (q11EdgeS001G003082P01LogY ^ 2) 0 6 = q11EdgeS001G003082P01LogH0 := by
  have hBridge1 : q11EdgeS001G003082P01LogY = N3.frac (33223077975) (2232246333527) := rfl
  have hInt2 : (2232246333527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2232246333527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4982923693544734524259729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (33223077975 : Int) * (33223077975 : Int) * (4982923693544734524259729 : Int) = (1103772910132930100625 : Int) * 2232246333527 * 2232246333527 := rfl
  have hBridge6 : (q11EdgeS001G003082P01LogY * q11EdgeS001G003082P01LogY) = N3.frac (1103772910132930100625) (4982923693544734524259729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P01LogY ^ 2) = (q11EdgeS001G003082P01LogY * q11EdgeS001G003082P01LogY) := pow_two q11EdgeS001G003082P01LogY
  have hBridge8 : (q11EdgeS001G003082P01LogY ^ 2) = N3.frac (1103772910132930100625) (4982923693544734524259729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P01LogH0 = N3.frac (33794493231335218585364282954866599419809141433885243203913095637464839756326926316520931978676490049470005481018758919021764) (33791997798795821440568052636938794801189473476422300028897178273818929190110808917922129902473735215566592467866959034886139) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082P01LogH1 = N3.frac (6782461817521722884830151133361316670484506427449401381709742042831082531329625525633621296339349291) (20344681081052431470939073953415064095993278253008954951249523782537817836676216081077984211762635873) := rfl
  have hInt19 : (4982923693544734524259729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20344681081052431470939073953415064095993278253008954951249523782537817836676216081077984211762635873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33791997798795821440568052636938794801189473476422300028897178273818929190110808917922129902473735215566592467866959034886139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1103772910132930100625 : Int) * (6782461817521722884830151133361316670484506427449401381709742042831082531329625525633621296339349291 : Int) * (33791997798795821440568052636938794801189473476422300028897178273818929190110808917922129902473735215566592467866959034886139 : Int) = (2495432539397144796230317927804618619667957462943175015917363645910566216117398598802076202754833903413013151799884135625 : Int) * 4982923693544734524259729 * 20344681081052431470939073953415064095993278253008954951249523782537817836676216081077984211762635873 := rfl
  have hBridge23 : ((q11EdgeS001G003082P01LogY ^ 2) * q11EdgeS001G003082P01LogH1) = N3.frac (2495432539397144796230317927804618619667957462943175015917363645910566216117398598802076202754833903413013151799884135625) (33791997798795821440568052636938794801189473476422300028897178273818929190110808917922129902473735215566592467866959034886139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33791997798795821440568052636938794801189473476422300028897178273818929190110808917922129902473735215566592467866959034886139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (33791997798795821440568052636938794801189473476422300028897178273818929190110808917922129902473735215566592467866959034886139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 33791997798795821440568052636938794801189473476422300028897178273818929190110808917922129902473735215566592467866959034886139 + (2495432539397144796230317927804618619667957462943175015917363645910566216117398598802076202754833903413013151799884135625 : Int) * 1) * (33791997798795821440568052636938794801189473476422300028897178273818929190110808917922129902473735215566592467866959034886139 : Int) = (33794493231335218585364282954866599419809141433885243203913095637464839756326926316520931978676490049470005481018758919021764 : Int) * 1 * 33791997798795821440568052636938794801189473476422300028897178273818929190110808917922129902473735215566592467866959034886139 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G003082P01LogY ^ 2) * q11EdgeS001G003082P01LogH1)) = N3.frac (33794493231335218585364282954866599419809141433885243203913095637464839756326926316520931978676490049470005481018758919021764) (33791997798795821440568052636938794801189473476422300028897178273818929190110808917922129902473735215566592467866959034886139) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33791997798795821440568052636938794801189473476422300028897178273818929190110808917922129902473735215566592467866959034886139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33791997798795821440568052636938794801189473476422300028897178273818929190110808917922129902473735215566592467866959034886139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33794493231335218585364282954866599419809141433885243203913095637464839756326926316520931978676490049470005481018758919021764 : Int) * 33791997798795821440568052636938794801189473476422300028897178273818929190110808917922129902473735215566592467866959034886139 = (33794493231335218585364282954866599419809141433885243203913095637464839756326926316520931978676490049470005481018758919021764 : Int) * 33791997798795821440568052636938794801189473476422300028897178273818929190110808917922129902473735215566592467866959034886139 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G003082P01LogY ^ 2) * q11EdgeS001G003082P01LogH1)) = q11EdgeS001G003082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082P01LogY ^ 2) 0 5 q11EdgeS001G003082P01LogH1 q11EdgeS001G003082P01LogH0 q11EdgeS001G003082P01LogH1_exact hBridge32
theorem q11EdgeS001G003082P01LogP0_exact : (q11EdgeS001G003082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G003082P01LogP0 := by
  have hBridge1 : q11EdgeS001G003082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G003082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G003082P01LogP1_exact : (q11EdgeS001G003082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G003082P01LogP1 := by
  have hBridge1 : q11EdgeS001G003082P01LogP1 = N3.frac (1103772910132930100625) (4982923693544734524259729) := rfl
  have hBridge2 : q11EdgeS001G003082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G003082P01LogY = N3.frac (33223077975) (2232246333527) := rfl
  have hInt4 : (2232246333527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2232246333527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4982923693544734524259729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (33223077975 : Int) * (33223077975 : Int) * (4982923693544734524259729 : Int) = (1103772910132930100625 : Int) * 2232246333527 * 2232246333527 := rfl
  have hBridge8 : (q11EdgeS001G003082P01LogY * q11EdgeS001G003082P01LogY) = N3.frac (1103772910132930100625) (4982923693544734524259729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P01LogY ^ 2) = (q11EdgeS001G003082P01LogY * q11EdgeS001G003082P01LogY) := pow_two q11EdgeS001G003082P01LogY
  have hBridge10 : (q11EdgeS001G003082P01LogY ^ 2) = N3.frac (1103772910132930100625) (4982923693544734524259729) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4982923693544734524259729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4982923693544734524259729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1103772910132930100625 : Int) * (4982923693544734524259729 : Int) = (1103772910132930100625 : Int) * 1 * 4982923693544734524259729 := rfl
  have hBridge15 : (q11EdgeS001G003082P01LogP0 * (q11EdgeS001G003082P01LogY ^ 2)) = N3.frac (1103772910132930100625) (4982923693544734524259729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4982923693544734524259729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4982923693544734524259729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1103772910132930100625 : Int) * 4982923693544734524259729 = (1103772910132930100625 : Int) * 4982923693544734524259729 := rfl
  have hBridge19 : (q11EdgeS001G003082P01LogP0 * (q11EdgeS001G003082P01LogY ^ 2)) = q11EdgeS001G003082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P01LogY ^ 2) 0 q11EdgeS001G003082P01LogP0 q11EdgeS001G003082P01LogP1 q11EdgeS001G003082P01LogP0_exact hBridge19
theorem q11EdgeS001G003082P01LogP2_exact : (q11EdgeS001G003082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G003082P01LogP2 := by
  have hBridge1 : q11EdgeS001G003082P01LogP2 = N3.frac (1218314637143317388004568549152172625390625) (24829528535689499383954509541638867282435451153441) := rfl
  have hBridge2 : q11EdgeS001G003082P01LogP1 = N3.frac (1103772910132930100625) (4982923693544734524259729) := rfl
  have hBridge3 : q11EdgeS001G003082P01LogY = N3.frac (33223077975) (2232246333527) := rfl
  have hInt4 : (2232246333527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2232246333527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4982923693544734524259729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (33223077975 : Int) * (33223077975 : Int) * (4982923693544734524259729 : Int) = (1103772910132930100625 : Int) * 2232246333527 * 2232246333527 := rfl
  have hBridge8 : (q11EdgeS001G003082P01LogY * q11EdgeS001G003082P01LogY) = N3.frac (1103772910132930100625) (4982923693544734524259729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P01LogY ^ 2) = (q11EdgeS001G003082P01LogY * q11EdgeS001G003082P01LogY) := pow_two q11EdgeS001G003082P01LogY
  have hBridge10 : (q11EdgeS001G003082P01LogY ^ 2) = N3.frac (1103772910132930100625) (4982923693544734524259729) := hBridge9.trans hBridge8
  have hInt11 : (4982923693544734524259729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4982923693544734524259729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24829528535689499383954509541638867282435451153441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1103772910132930100625 : Int) * (1103772910132930100625 : Int) * (24829528535689499383954509541638867282435451153441 : Int) = (1218314637143317388004568549152172625390625 : Int) * 4982923693544734524259729 * 4982923693544734524259729 := rfl
  have hBridge15 : (q11EdgeS001G003082P01LogP1 * (q11EdgeS001G003082P01LogY ^ 2)) = N3.frac (1218314637143317388004568549152172625390625) (24829528535689499383954509541638867282435451153441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24829528535689499383954509541638867282435451153441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24829528535689499383954509541638867282435451153441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1218314637143317388004568549152172625390625 : Int) * 24829528535689499383954509541638867282435451153441 = (1218314637143317388004568549152172625390625 : Int) * 24829528535689499383954509541638867282435451153441 := rfl
  have hBridge19 : (q11EdgeS001G003082P01LogP1 * (q11EdgeS001G003082P01LogY ^ 2)) = q11EdgeS001G003082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P01LogY ^ 2) 1 q11EdgeS001G003082P01LogP1 q11EdgeS001G003082P01LogP2 q11EdgeS001G003082P01LogP1_exact hBridge19
theorem q11EdgeS001G003082P01LogP3_exact : (q11EdgeS001G003082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G003082P01LogP3 := by
  have hBridge1 : q11EdgeS001G003082P01LogP3 = N3.frac (1344742692497224207719773263725931076748258608499296211181640625) (123723646040032303986098014704989732809643359653362307782807611389716077489) := rfl
  have hBridge2 : q11EdgeS001G003082P01LogP2 = N3.frac (1218314637143317388004568549152172625390625) (24829528535689499383954509541638867282435451153441) := rfl
  have hBridge3 : q11EdgeS001G003082P01LogY = N3.frac (33223077975) (2232246333527) := rfl
  have hInt4 : (2232246333527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2232246333527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4982923693544734524259729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (33223077975 : Int) * (33223077975 : Int) * (4982923693544734524259729 : Int) = (1103772910132930100625 : Int) * 2232246333527 * 2232246333527 := rfl
  have hBridge8 : (q11EdgeS001G003082P01LogY * q11EdgeS001G003082P01LogY) = N3.frac (1103772910132930100625) (4982923693544734524259729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P01LogY ^ 2) = (q11EdgeS001G003082P01LogY * q11EdgeS001G003082P01LogY) := pow_two q11EdgeS001G003082P01LogY
  have hBridge10 : (q11EdgeS001G003082P01LogY ^ 2) = N3.frac (1103772910132930100625) (4982923693544734524259729) := hBridge9.trans hBridge8
  have hInt11 : (24829528535689499383954509541638867282435451153441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4982923693544734524259729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (123723646040032303986098014704989732809643359653362307782807611389716077489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1218314637143317388004568549152172625390625 : Int) * (1103772910132930100625 : Int) * (123723646040032303986098014704989732809643359653362307782807611389716077489 : Int) = (1344742692497224207719773263725931076748258608499296211181640625 : Int) * 24829528535689499383954509541638867282435451153441 * 4982923693544734524259729 := rfl
  have hBridge15 : (q11EdgeS001G003082P01LogP2 * (q11EdgeS001G003082P01LogY ^ 2)) = N3.frac (1344742692497224207719773263725931076748258608499296211181640625) (123723646040032303986098014704989732809643359653362307782807611389716077489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (123723646040032303986098014704989732809643359653362307782807611389716077489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (123723646040032303986098014704989732809643359653362307782807611389716077489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1344742692497224207719773263725931076748258608499296211181640625 : Int) * 123723646040032303986098014704989732809643359653362307782807611389716077489 = (1344742692497224207719773263725931076748258608499296211181640625 : Int) * 123723646040032303986098014704989732809643359653362307782807611389716077489 := rfl
  have hBridge19 : (q11EdgeS001G003082P01LogP2 * (q11EdgeS001G003082P01LogY ^ 2)) = q11EdgeS001G003082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P01LogY ^ 2) 2 q11EdgeS001G003082P01LogP2 q11EdgeS001G003082P01LogP3 q11EdgeS001G003082P01LogP2_exact hBridge19
theorem q11EdgeS001G003082P01LogP4_exact : (q11EdgeS001G003082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G003082P01LogP4 := by
  have hBridge1 : q11EdgeS001G003082P01LogP4 = N3.frac (1484290555077653112105688046308343748791131422189779526589267936824525488433837890625) (616505487304619135483002241012577699878584189485119847007561326743570237475036850941757097326140481) := rfl
  have hBridge2 : q11EdgeS001G003082P01LogP3 = N3.frac (1344742692497224207719773263725931076748258608499296211181640625) (123723646040032303986098014704989732809643359653362307782807611389716077489) := rfl
  have hBridge3 : q11EdgeS001G003082P01LogY = N3.frac (33223077975) (2232246333527) := rfl
  have hInt4 : (2232246333527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2232246333527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4982923693544734524259729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (33223077975 : Int) * (33223077975 : Int) * (4982923693544734524259729 : Int) = (1103772910132930100625 : Int) * 2232246333527 * 2232246333527 := rfl
  have hBridge8 : (q11EdgeS001G003082P01LogY * q11EdgeS001G003082P01LogY) = N3.frac (1103772910132930100625) (4982923693544734524259729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P01LogY ^ 2) = (q11EdgeS001G003082P01LogY * q11EdgeS001G003082P01LogY) := pow_two q11EdgeS001G003082P01LogY
  have hBridge10 : (q11EdgeS001G003082P01LogY ^ 2) = N3.frac (1103772910132930100625) (4982923693544734524259729) := hBridge9.trans hBridge8
  have hInt11 : (123723646040032303986098014704989732809643359653362307782807611389716077489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4982923693544734524259729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (616505487304619135483002241012577699878584189485119847007561326743570237475036850941757097326140481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1344742692497224207719773263725931076748258608499296211181640625 : Int) * (1103772910132930100625 : Int) * (616505487304619135483002241012577699878584189485119847007561326743570237475036850941757097326140481 : Int) = (1484290555077653112105688046308343748791131422189779526589267936824525488433837890625 : Int) * 123723646040032303986098014704989732809643359653362307782807611389716077489 * 4982923693544734524259729 := rfl
  have hBridge15 : (q11EdgeS001G003082P01LogP3 * (q11EdgeS001G003082P01LogY ^ 2)) = N3.frac (1484290555077653112105688046308343748791131422189779526589267936824525488433837890625) (616505487304619135483002241012577699878584189485119847007561326743570237475036850941757097326140481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (616505487304619135483002241012577699878584189485119847007561326743570237475036850941757097326140481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (616505487304619135483002241012577699878584189485119847007561326743570237475036850941757097326140481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1484290555077653112105688046308343748791131422189779526589267936824525488433837890625 : Int) * 616505487304619135483002241012577699878584189485119847007561326743570237475036850941757097326140481 = (1484290555077653112105688046308343748791131422189779526589267936824525488433837890625 : Int) * 616505487304619135483002241012577699878584189485119847007561326743570237475036850941757097326140481 := rfl
  have hBridge19 : (q11EdgeS001G003082P01LogP3 * (q11EdgeS001G003082P01LogY ^ 2)) = q11EdgeS001G003082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P01LogY ^ 2) 3 q11EdgeS001G003082P01LogP3 q11EdgeS001G003082P01LogP4 q11EdgeS001G003082P01LogP3_exact hBridge19
theorem q11EdgeS001G003082P01LogP5_exact : (q11EdgeS001G003082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G003082P01LogP5 := by
  have hBridge1 : q11EdgeS001G003082P01LogP5 = N3.frac (1638319705460883344362661055307028854514123906366746342381145395714578907624958907148805313205718994140625) (3071999799890529221869822966994435891017224861492936366263379843074448108191891719811102718406703201415144769806087184989649) := rfl
  have hBridge2 : q11EdgeS001G003082P01LogP4 = N3.frac (1484290555077653112105688046308343748791131422189779526589267936824525488433837890625) (616505487304619135483002241012577699878584189485119847007561326743570237475036850941757097326140481) := rfl
  have hBridge3 : q11EdgeS001G003082P01LogY = N3.frac (33223077975) (2232246333527) := rfl
  have hInt4 : (2232246333527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2232246333527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4982923693544734524259729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (33223077975 : Int) * (33223077975 : Int) * (4982923693544734524259729 : Int) = (1103772910132930100625 : Int) * 2232246333527 * 2232246333527 := rfl
  have hBridge8 : (q11EdgeS001G003082P01LogY * q11EdgeS001G003082P01LogY) = N3.frac (1103772910132930100625) (4982923693544734524259729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P01LogY ^ 2) = (q11EdgeS001G003082P01LogY * q11EdgeS001G003082P01LogY) := pow_two q11EdgeS001G003082P01LogY
  have hBridge10 : (q11EdgeS001G003082P01LogY ^ 2) = N3.frac (1103772910132930100625) (4982923693544734524259729) := hBridge9.trans hBridge8
  have hInt11 : (616505487304619135483002241012577699878584189485119847007561326743570237475036850941757097326140481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4982923693544734524259729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3071999799890529221869822966994435891017224861492936366263379843074448108191891719811102718406703201415144769806087184989649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1484290555077653112105688046308343748791131422189779526589267936824525488433837890625 : Int) * (1103772910132930100625 : Int) * (3071999799890529221869822966994435891017224861492936366263379843074448108191891719811102718406703201415144769806087184989649 : Int) = (1638319705460883344362661055307028854514123906366746342381145395714578907624958907148805313205718994140625 : Int) * 616505487304619135483002241012577699878584189485119847007561326743570237475036850941757097326140481 * 4982923693544734524259729 := rfl
  have hBridge15 : (q11EdgeS001G003082P01LogP4 * (q11EdgeS001G003082P01LogY ^ 2)) = N3.frac (1638319705460883344362661055307028854514123906366746342381145395714578907624958907148805313205718994140625) (3071999799890529221869822966994435891017224861492936366263379843074448108191891719811102718406703201415144769806087184989649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3071999799890529221869822966994435891017224861492936366263379843074448108191891719811102718406703201415144769806087184989649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3071999799890529221869822966994435891017224861492936366263379843074448108191891719811102718406703201415144769806087184989649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1638319705460883344362661055307028854514123906366746342381145395714578907624958907148805313205718994140625 : Int) * 3071999799890529221869822966994435891017224861492936366263379843074448108191891719811102718406703201415144769806087184989649 = (1638319705460883344362661055307028854514123906366746342381145395714578907624958907148805313205718994140625 : Int) * 3071999799890529221869822966994435891017224861492936366263379843074448108191891719811102718406703201415144769806087184989649 := rfl
  have hBridge19 : (q11EdgeS001G003082P01LogP4 * (q11EdgeS001G003082P01LogY ^ 2)) = q11EdgeS001G003082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P01LogY ^ 2) 4 q11EdgeS001G003082P01LogP4 q11EdgeS001G003082P01LogP5 q11EdgeS001G003082P01LogP4_exact hBridge19
theorem q11EdgeS001G003082P01LogP6_exact : (q11EdgeS001G003082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G003082P01LogP6 := by
  have hBridge1 : q11EdgeS001G003082P01LogP6 = N3.frac (1808332909024684103480542073327425242775753216131332113918942852007558649848916499544145010869318604937841472685337066650390625) (15307540589439201215483344747761247268676304628578077671859454715203760188129980211177755189348882846071675407272992478080358572788558611412252545121) := rfl
  have hBridge2 : q11EdgeS001G003082P01LogP5 = N3.frac (1638319705460883344362661055307028854514123906366746342381145395714578907624958907148805313205718994140625) (3071999799890529221869822966994435891017224861492936366263379843074448108191891719811102718406703201415144769806087184989649) := rfl
  have hBridge3 : q11EdgeS001G003082P01LogY = N3.frac (33223077975) (2232246333527) := rfl
  have hInt4 : (2232246333527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2232246333527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4982923693544734524259729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (33223077975 : Int) * (33223077975 : Int) * (4982923693544734524259729 : Int) = (1103772910132930100625 : Int) * 2232246333527 * 2232246333527 := rfl
  have hBridge8 : (q11EdgeS001G003082P01LogY * q11EdgeS001G003082P01LogY) = N3.frac (1103772910132930100625) (4982923693544734524259729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P01LogY ^ 2) = (q11EdgeS001G003082P01LogY * q11EdgeS001G003082P01LogY) := pow_two q11EdgeS001G003082P01LogY
  have hBridge10 : (q11EdgeS001G003082P01LogY ^ 2) = N3.frac (1103772910132930100625) (4982923693544734524259729) := hBridge9.trans hBridge8
  have hInt11 : (3071999799890529221869822966994435891017224861492936366263379843074448108191891719811102718406703201415144769806087184989649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4982923693544734524259729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15307540589439201215483344747761247268676304628578077671859454715203760188129980211177755189348882846071675407272992478080358572788558611412252545121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1638319705460883344362661055307028854514123906366746342381145395714578907624958907148805313205718994140625 : Int) * (1103772910132930100625 : Int) * (15307540589439201215483344747761247268676304628578077671859454715203760188129980211177755189348882846071675407272992478080358572788558611412252545121 : Int) = (1808332909024684103480542073327425242775753216131332113918942852007558649848916499544145010869318604937841472685337066650390625 : Int) * 3071999799890529221869822966994435891017224861492936366263379843074448108191891719811102718406703201415144769806087184989649 * 4982923693544734524259729 := rfl
  have hBridge15 : (q11EdgeS001G003082P01LogP5 * (q11EdgeS001G003082P01LogY ^ 2)) = N3.frac (1808332909024684103480542073327425242775753216131332113918942852007558649848916499544145010869318604937841472685337066650390625) (15307540589439201215483344747761247268676304628578077671859454715203760188129980211177755189348882846071675407272992478080358572788558611412252545121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15307540589439201215483344747761247268676304628578077671859454715203760188129980211177755189348882846071675407272992478080358572788558611412252545121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15307540589439201215483344747761247268676304628578077671859454715203760188129980211177755189348882846071675407272992478080358572788558611412252545121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1808332909024684103480542073327425242775753216131332113918942852007558649848916499544145010869318604937841472685337066650390625 : Int) * 15307540589439201215483344747761247268676304628578077671859454715203760188129980211177755189348882846071675407272992478080358572788558611412252545121 = (1808332909024684103480542073327425242775753216131332113918942852007558649848916499544145010869318604937841472685337066650390625 : Int) * 15307540589439201215483344747761247268676304628578077671859454715203760188129980211177755189348882846071675407272992478080358572788558611412252545121 := rfl
  have hBridge19 : (q11EdgeS001G003082P01LogP5 * (q11EdgeS001G003082P01LogY ^ 2)) = q11EdgeS001G003082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P01LogY ^ 2) 5 q11EdgeS001G003082P01LogP5 q11EdgeS001G003082P01LogP6 q11EdgeS001G003082P01LogP5_exact hBridge19
def q11EdgeS001G003082P01LogPositive : QI := ⟨((1556977797109 : Rat) / 1099511627776), ((1556977797111 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G003082P01LogPositive_exact : logPos q11EdgeS001G003082P01LogArgument q11EdgeS001G003082P01LogK = q11EdgeS001G003082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G003082P01LogArgument q11EdgeS001G003082P01LogK q11EdgeS001G003082P01LogDown q11EdgeS001G003082P01LogUp q11EdgeS001G003082P01LogY q11EdgeS001G003082P01LogH0 q11EdgeS001G003082P01LogP6 q11EdgeS001G003082P01LogPositive
    q11EdgeS001G003082P01LogDown_exact q11EdgeS001G003082P01LogUp_exact q11EdgeS001G003082P01LogY_exact q11EdgeS001G003082P01LogH0_exact q11EdgeS001G003082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082P01LogDown = N3.frac (1132734705751) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G003082P01LogUp = N3.frac (141591838219) (137438953472) := rfl
  have hBridge6 : q11EdgeS001G003082P01LogY = N3.frac (33223077975) (2232246333527) := rfl
  have hBridge7 : q11EdgeS001G003082P01LogH0 = N3.frac (33794493231335218585364282954866599419809141433885243203913095637464839756326926316520931978676490049470005481018758919021764) (33791997798795821440568052636938794801189473476422300028897178273818929190110808917922129902473735215566592467866959034886139) := rfl
  have hBridge8 : q11EdgeS001G003082P01LogP6 = N3.frac (1808332909024684103480542073327425242775753216131332113918942852007558649848916499544145010869318604937841472685337066650390625) (15307540589439201215483344747761247268676304628578077671859454715203760188129980211177755189348882846071675407272992478080358572788558611412252545121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1132734705751 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1132734705750 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G003082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2232246333527 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2232246333526 rfl
  have hInt15 : (0 : Int) * 2232246333527 ≤ (33223077975 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33223077975 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G003082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2232246333527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33791997798795821440568052636938794801189473476422300028897178273818929190110808917922129902473735215566592467866959034886139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (75432063188914427066396210834936968780061411066171293721006072351008387540914088753883768754091605522365149012305033868051690266663282253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (33223077975 : Int) * (33794493231335218585364282954866599419809141433885243203913095637464839756326926316520931978676490049470005481018758919021764 : Int) * (75432063188914427066396210834936968780061411066171293721006072351008387540914088753883768754091605522365149012305033868051690266663282253 : Int) = (1122757083750259680425226766389496438247408865475772742165443601487126702545329472605854453847240066212853599519563610004386776094047900 : Int) * 2232246333527 * 33791997798795821440568052636938794801189473476422300028897178273818929190110808917922129902473735215566592467866959034886139 := rfl
  have hBridge21 : (q11EdgeS001G003082P01LogY * q11EdgeS001G003082P01LogH0) = N3.frac (1122757083750259680425226766389496438247408865475772742165443601487126702545329472605854453847240066212853599519563610004386776094047900) (75432063188914427066396210834936968780061411066171293721006072351008387540914088753883768754091605522365149012305033868051690266663282253) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (75432063188914427066396210834936968780061411066171293721006072351008387540914088753883768754091605522365149012305033868051690266663282253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (75432063188914427066396210834936968780061411066171293721006072351008387540914088753883768754091605522365149012305033868051690266663282253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1122757083750259680425226766389496438247408865475772742165443601487126702545329472605854453847240066212853599519563610004386776094047900 : Int) * (75432063188914427066396210834936968780061411066171293721006072351008387540914088753883768754091605522365149012305033868051690266663282253 : Int) = (2245514167500519360850453532778992876494817730951545484330887202974253405090658945211708907694480132425707199039127220008773552188095800 : Int) * 1 * 75432063188914427066396210834936968780061411066171293721006072351008387540914088753883768754091605522365149012305033868051690266663282253 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G003082P01LogY * q11EdgeS001G003082P01LogH0)) = N3.frac (2245514167500519360850453532778992876494817730951545484330887202974253405090658945211708907694480132425707199039127220008773552188095800) (75432063188914427066396210834936968780061411066171293721006072351008387540914088753883768754091605522365149012305033868051690266663282253) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2232246333527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (15307540589439201215483344747761247268676304628578077671859454715203760188129980211177755189348882846071675407272992478080358572788558611412252545121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (34170201356091389330346298176324576857079124081726753426458092012463085662676920072908609203886441375576962142931191928764330339380722512540143083330526382571767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33223077975 : Int) * (1808332909024684103480542073327425242775753216131332113918942852007558649848916499544145010869318604937841472685337066650390625 : Int) * (34170201356091389330346298176324576857079124081726753426458092012463085662676920072908609203886441375576962142931191928764330339380722512540143083330526382571767 : Int) = (60078385241285661169677018197425216546722154538888274661350621201816006313316274833619181650818594546968127275213786004483699798583984375 : Int) * 2232246333527 * 15307540589439201215483344747761247268676304628578077671859454715203760188129980211177755189348882846071675407272992478080358572788558611412252545121 := rfl
  have hBridge31 : (q11EdgeS001G003082P01LogY * q11EdgeS001G003082P01LogP6) = N3.frac (60078385241285661169677018197425216546722154538888274661350621201816006313316274833619181650818594546968127275213786004483699798583984375) (34170201356091389330346298176324576857079124081726753426458092012463085662676920072908609203886441375576962142931191928764330339380722512540143083330526382571767) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2232246333527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2232246333527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4982923693544734524259729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (33223077975 : Int) * (33223077975 : Int) * (4982923693544734524259729 : Int) = (1103772910132930100625 : Int) * 2232246333527 * 2232246333527 := rfl
  have hBridge36 : (q11EdgeS001G003082P01LogY * q11EdgeS001G003082P01LogY) = N3.frac (1103772910132930100625) (4982923693544734524259729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G003082P01LogY ^ 2) = (q11EdgeS001G003082P01LogY * q11EdgeS001G003082P01LogY) := pow_two q11EdgeS001G003082P01LogY
  have hBridge38 : (q11EdgeS001G003082P01LogY ^ 2) = N3.frac (1103772910132930100625) (4982923693544734524259729) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4982923693544734524259729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4982923693544734524259729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4982923693544734524259729 - (1103772910132930100625 : Int) * 1) * (4982923693544734524259729 : Int) = (4981819920634601594159104 : Int) * 1 * 4982923693544734524259729 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G003082P01LogY ^ 2)) = N3.frac (4981819920634601594159104) (4982923693544734524259729) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (34170201356091389330346298176324576857079124081726753426458092012463085662676920072908609203886441375576962142931191928764330339380722512540143083330526382571767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4982923693544734524259729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34162632277191083953195924297959058477119182770799782504794855172534507222929256612628617815944440946842959535784787259856476994134238171521743624292082376507392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4981819920634601594159104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (60078385241285661169677018197425216546722154538888274661350621201816006313316274833619181650818594546968127275213786004483699798583984375 : Int) * 4982923693544734524259729 * (34162632277191083953195924297959058477119182770799782504794855172534507222929256612628617815944440946842959535784787259856476994134238171521743624292082376507392 : Int) = (60078385241285661169677018197425216546722154538888274661350621201816006313316274833619181650818594546968127275213786004483699798583984375 : Int) * 34170201356091389330346298176324576857079124081726753426458092012463085662676920072908609203886441375576962142931191928764330339380722512540143083330526382571767 * (4981819920634601594159104 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G003082P01LogY * q11EdgeS001G003082P01LogP6) / ((1 : Rat) - (q11EdgeS001G003082P01LogY ^ 2))) = N3.frac (60078385241285661169677018197425216546722154538888274661350621201816006313316274833619181650818594546968127275213786004483699798583984375) (34162632277191083953195924297959058477119182770799782504794855172534507222929256612628617815944440946842959535784787259856476994134238171521743624292082376507392) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (34162632277191083953195924297959058477119182770799782504794855172534507222929256612628617815944440946842959535784787259856476994134238171521743624292082376507392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (17081316138595541976597962148979529238559591385399891252397427586267253611464628306314308907972220473421479767892393629928238497067119085760871812146041188253696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (60078385241285661169677018197425216546722154538888274661350621201816006313316274833619181650818594546968127275213786004483699798583984375 : Int) * (17081316138595541976597962148979529238559591385399891252397427586267253611464628306314308907972220473421479767892393629928238497067119085760871812146041188253696 : Int) = (60078385241285661169677018197425216546722154538888274661350621201816006313316274833619181650818594546968127275213786004483699798583984375 : Int) * 1 * 34162632277191083953195924297959058477119182770799782504794855172534507222929256612628617815944440946842959535784787259856476994134238171521743624292082376507392 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G003082P01LogY * q11EdgeS001G003082P01LogP6) / ((1 : Rat) - (q11EdgeS001G003082P01LogY ^ 2)))) = N3.frac (60078385241285661169677018197425216546722154538888274661350621201816006313316274833619181650818594546968127275213786004483699798583984375) (17081316138595541976597962148979529238559591385399891252397427586267253611464628306314308907972220473421479767892393629928238497067119085760871812146041188253696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G003082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G003082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G003082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G003082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((141591838219 : Int) * 1099511627776 - (1132734705751 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G003082P01LogUp - q11EdgeS001G003082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1132734705751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1132734705751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1132734705751 : Int) = (1 : Int) * 1099511627776 * (1132734705751 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G003082P01LogUp - q11EdgeS001G003082P01LogDown) / q11EdgeS001G003082P01LogDown) = N3.frac (1) (1132734705751) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (75432063188914427066396210834936968780061411066171293721006072351008387540914088753883768754091605522365149012305033868051690266663282253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (17081316138595541976597962148979529238559591385399891252397427586267253611464628306314308907972220473421479767892393629928238497067119085760871812146041188253696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (17081316138595541976597962148979529238559591385399891252397427586267253611464628306314308907972220473421479767892393629928238497067119085760871812146041188253696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((2245514167500519360850453532778992876494817730951545484330887202974253405090658945211708907694480132425707199039127220008773552188095800 : Int) * 17081316138595541976597962148979529238559591385399891252397427586267253611464628306314308907972220473421479767892393629928238497067119085760871812146041188253696 - (60078385241285661169677018197425216546722154538888274661350621201816006313316274833619181650818594546968127275213786004483699798583984375 : Int) * 75432063188914427066396210834936968780061411066171293721006072351008387540914088753883768754091605522365149012305033868051690266663282253) * (17081316138595541976597962148979529238559591385399891252397427586267253611464628306314308907972220473421479767892393629928238497067119085760871812146041188253696 : Int) = (508488509623695946937809940658500592046703661020035992785671783319798229715753120676723436198189217310098459697850830775039203574638101246914593107112324841225 : Int) * 75432063188914427066396210834936968780061411066171293721006072351008387540914088753883768754091605522365149012305033868051690266663282253 * 17081316138595541976597962148979529238559591385399891252397427586267253611464628306314308907972220473421479767892393629928238497067119085760871812146041188253696 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G003082P01LogY * q11EdgeS001G003082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G003082P01LogY * q11EdgeS001G003082P01LogP6) / ((1 : Rat) - (q11EdgeS001G003082P01LogY ^ 2))))) = N3.frac (508488509623695946937809940658500592046703661020035992785671783319798229715753120676723436198189217310098459697850830775039203574638101246914593107112324841225) (17081316138595541976597962148979529238559591385399891252397427586267253611464628306314308907972220473421479767892393629928238497067119085760871812146041188253696) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G003082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (17081316138595541976597962148979529238559591385399891252397427586267253611464628306314308907972220473421479767892393629928238497067119085760871812146041188253696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (8145006245897074688242894243707432383804126446437783838461602967389704519016565468938021139131651150427570232340046706165427444966849844818530946801205248000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((508488509623695946937809940658500592046703661020035992785671783319798229715753120676723436198189217310098459697850830775039203574638101246914593107112324841225 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 17081316138595541976597962148979529238559591385399891252397427586267253611464628306314308907972220473421479767892393629928238497067119085760871812146041188253696) * (8145006245897074688242894243707432383804126446437783838461602967389704519016565468938021139131651150427570232340046706165427444966849844818530946801205248000000000000000000000 : Int) = (11533842445881309419245610080284222177486874209915632816304789415299493708454769252905533911551457504724919560834050480564835940807111942662051001527053724237727679181692268957 : Int) * 17081316138595541976597962148979529238559591385399891252397427586267253611464628306314308907972220473421479767892393629928238497067119085760871812146041188253696 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G003082P01LogY * q11EdgeS001G003082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G003082P01LogY * q11EdgeS001G003082P01LogP6) / ((1 : Rat) - (q11EdgeS001G003082P01LogY ^ 2))))) + ((q11EdgeS001G003082P01LogK : Rat) * L2.lo)) = N3.frac (11533842445881309419245610080284222177486874209915632816304789415299493708454769252905533911551457504724919560834050480564835940807111942662051001527053724237727679181692268957) (8145006245897074688242894243707432383804126446437783838461602967389704519016565468938021139131651150427570232340046706165427444966849844818530946801205248000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (75432063188914427066396210834936968780061411066171293721006072351008387540914088753883768754091605522365149012305033868051690266663282253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (17081316138595541976597962148979529238559591385399891252397427586267253611464628306314308907972220473421479767892393629928238497067119085760871812146041188253696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (17081316138595541976597962148979529238559591385399891252397427586267253611464628306314308907972220473421479767892393629928238497067119085760871812146041188253696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((2245514167500519360850453532778992876494817730951545484330887202974253405090658945211708907694480132425707199039127220008773552188095800 : Int) * 17081316138595541976597962148979529238559591385399891252397427586267253611464628306314308907972220473421479767892393629928238497067119085760871812146041188253696 + (60078385241285661169677018197425216546722154538888274661350621201816006313316274833619181650818594546968127275213786004483699798583984375 : Int) * 75432063188914427066396210834936968780061411066171293721006072351008387540914088753883768754091605522365149012305033868051690266663282253) * (17081316138595541976597962148979529238559591385399891252397427586267253611464628306314308907972220473421479767892393629928238497067119085760871812146041188253696 : Int) = (508488509623695946937930097428983163369043015056430843218765227628876006265075821919127068210815849859765698061152467964133139829188528818923560506709492809975 : Int) * 75432063188914427066396210834936968780061411066171293721006072351008387540914088753883768754091605522365149012305033868051690266663282253 * 17081316138595541976597962148979529238559591385399891252397427586267253611464628306314308907972220473421479767892393629928238497067119085760871812146041188253696 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G003082P01LogY * q11EdgeS001G003082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G003082P01LogY * q11EdgeS001G003082P01LogP6) / ((1 : Rat) - (q11EdgeS001G003082P01LogY ^ 2))))) = N3.frac (508488509623695946937930097428983163369043015056430843218765227628876006265075821919127068210815849859765698061152467964133139829188528818923560506709492809975) (17081316138595541976597962148979529238559591385399891252397427586267253611464628306314308907972220473421479767892393629928238497067119085760871812146041188253696) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (17081316138595541976597962148979529238559591385399891252397427586267253611464628306314308907972220473421479767892393629928238497067119085760871812146041188253696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1132734705751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (17081316138595541976597962148979529238559591385399891252397427586267253611464628306314308907972220473421479767892393629928238497067119085760871812146041188253696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((508488509623695946937930097428983163369043015056430843218765227628876006265075821919127068210815849859765698061152467964133139829188528818923560506709492809975 : Int) * 1132734705751 + (1 : Int) * 17081316138595541976597962148979529238559591385399891252397427586267253611464628306314308907972220473421479767892393629928238497067119085760871812146041188253696) * (17081316138595541976597962148979529238559591385399891252397427586267253611464628306314308907972220473421479767892393629928238497067119085760871812146041188253696 : Int) = (508488509638775661589447441265736568860912112255289864130512401957462768922355396359152429578953027682441485088082099921219013727752224012888491593634395111671 : Int) * 17081316138595541976597962148979529238559591385399891252397427586267253611464628306314308907972220473421479767892393629928238497067119085760871812146041188253696 * 1132734705751 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G003082P01LogY * q11EdgeS001G003082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G003082P01LogY * q11EdgeS001G003082P01LogP6) / ((1 : Rat) - (q11EdgeS001G003082P01LogY ^ 2))))) + ((q11EdgeS001G003082P01LogUp - q11EdgeS001G003082P01LogDown) / q11EdgeS001G003082P01LogDown)) = N3.frac (508488509638775661589447441265736568860912112255289864130512401957462768922355396359152429578953027682441485088082099921219013727752224012888491593634395111671) (17081316138595541976597962148979529238559591385399891252397427586267253611464628306314308907972220473421479767892393629928238497067119085760871812146041188253696) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G003082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (17081316138595541976597962148979529238559591385399891252397427586267253611464628306314308907972220473421479767892393629928238497067119085760871812146041188253696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (8145006245897074688242894243707432383804126446437783838461602967389704519016565468938021139131651150427570232340046706165427444966849844818530946801205248000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((508488509638775661589447441265736568860912112255289864130512401957462768922355396359152429578953027682441485088082099921219013727752224012888491593634395111671 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 17081316138595541976597962148979529238559591385399891252397427586267253611464628306314308907972220473421479767892393629928238497067119085760871812146041188253696) * (8145006245897074688242894243707432383804126446437783838461602967389704519016565468938021139131651150427570232340046706165427444966849844818530946801205248000000000000000000000 : Int) = (11533842445888499987542900945650407871593645858100033818150130049363435817425123872339396359577968252150462222122395679240479275047500293161123255460319557349475298631447023203 : Int) * 17081316138595541976597962148979529238559591385399891252397427586267253611464628306314308907972220473421479767892393629928238497067119085760871812146041188253696 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G003082P01LogY * q11EdgeS001G003082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G003082P01LogY * q11EdgeS001G003082P01LogP6) / ((1 : Rat) - (q11EdgeS001G003082P01LogY ^ 2))))) + ((q11EdgeS001G003082P01LogUp - q11EdgeS001G003082P01LogDown) / q11EdgeS001G003082P01LogDown)) + ((q11EdgeS001G003082P01LogK : Rat) * L2.hi)) = N3.frac (11533842445888499987542900945650407871593645858100033818150130049363435817425123872339396359577968252150462222122395679240479275047500293161123255460319557349475298631447023203) (8145006245897074688242894243707432383804126446437783838461602967389704519016565468938021139131651150427570232340046706165427444966849844818530946801205248000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (8145006245897074688242894243707432383804126446437783838461602967389704519016565468938021139131651150427570232340046706165427444966849844818530946801205248000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1556977797109 : Int) * 8145006245897074688242894243707432383804126446437783838461602967389704519016565468938021139131651150427570232340046706165427444966849844818530946801205248000000000000000000000 ≤ (11533842445881309419245610080284222177486874209915632816304789415299493708454769252905533911551457504724919560834050480564835940807111942662051001527053724237727679181692268957 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7006388801397539825444513072714839499702396452533307713441899986939612026441289789438445274803633635120669325579185383359834397066463939657284860816957296473174299225863749632 rfl
  have hInt114 : (11533842445881309419245610080284222177486874209915632816304789415299493708454769252905533911551457504724919560834050480564835940807111942662051001527053724237727679181692268957 : Int) * 1099511627776 < ((1556977797109 : Int)+1) * 8145006245897074688242894243707432383804126446437783838461602967389704519016565468938021139131651150427570232340046706165427444966849844818530946801205248000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1138617444499534862798381170992592884101729993904476125019702980450092492575275679499575864328017515306900906760861322805593047900385905161246085984247951526825700774136250367 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G003082P01LogY * q11EdgeS001G003082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G003082P01LogY * q11EdgeS001G003082P01LogP6) / ((1 : Rat) - (q11EdgeS001G003082P01LogY ^ 2))))) + ((q11EdgeS001G003082P01LogK : Rat) * L2.lo))) = N3.frac (1556977797109) 1099511627776 := root129_rdn_cert (1556977797109 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (8145006245897074688242894243707432383804126446437783838461602967389704519016565468938021139131651150427570232340046706165427444966849844818530946801205248000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1556977797111 : Int)-1) * 8145006245897074688242894243707432383804126446437783838461602967389704519016565468938021139131651150427570232340046706165427444966849844818530946801205248000000000000000000000 < (11533842445888499987542900945650407871593645858100033818150130049363435817425123872339396359577968252150462222122395679240479275047500293161123255460319557349475298631447023203 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6767496008689245206912113664628312355455410556591184235821239320974886449111828125009454839088795357972549786489860551847838691722169994841088554438136417766021584240171286527 rfl
  have hInt118 : (11533842445888499987542900945650407871593645858100033818150130049363435817425123872339396359577968252150462222122395679240479275047500293161123255460319557349475298631447023203 : Int) * 1099511627776 ≤ (1556977797111 : Int) * 8145006245897074688242894243707432383804126446437783838461602967389704519016565468938021139131651150427570232340046706165427444966849844818530946801205248000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1377510237207829481330780579079120028348715889846599602640363646414818069904737343928566300042855792455020445850186154317588753244679849977442392363068830233978415759828713472 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G003082P01LogY * q11EdgeS001G003082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G003082P01LogY * q11EdgeS001G003082P01LogP6) / ((1 : Rat) - (q11EdgeS001G003082P01LogY ^ 2))))) + ((q11EdgeS001G003082P01LogUp - q11EdgeS001G003082P01LogDown) / q11EdgeS001G003082P01LogDown)) + ((q11EdgeS001G003082P01LogK : Rat) * L2.hi))) = N3.frac (1556977797111) 1099511627776 := root129_rup_cert (1556977797111 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G003082P01LogPositive.lo = N3.frac (1556977797109) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G003082P01LogPositive.hi = N3.frac (1556977797111) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1556977797109 : Int) * 1099511627776 = (1556977797109 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G003082P01LogY * q11EdgeS001G003082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G003082P01LogY * q11EdgeS001G003082P01LogP6) / ((1 : Rat) - (q11EdgeS001G003082P01LogY ^ 2))))) + ((q11EdgeS001G003082P01LogK : Rat) * L2.lo))) = q11EdgeS001G003082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1556977797111 : Int) * 1099511627776 = (1556977797111 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G003082P01LogY * q11EdgeS001G003082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G003082P01LogY * q11EdgeS001G003082P01LogP6) / ((1 : Rat) - (q11EdgeS001G003082P01LogY ^ 2))))) + ((q11EdgeS001G003082P01LogUp - q11EdgeS001G003082P01LogDown) / q11EdgeS001G003082P01LogDown)) + ((q11EdgeS001G003082P01LogK : Rat) * L2.hi))) = q11EdgeS001G003082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G003082P01LogValue : QI := ⟨((1556977797109 : Rat) / 1099511627776), ((1556977797111 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G003082P01LogValue_exact : logI q11EdgeS001G003082P01LogArgument = q11EdgeS001G003082P01LogValue := by
  refine q11LogI082_exact q11EdgeS001G003082P01LogArgument q11EdgeS001G003082P01LogK q11EdgeS001G003082P01LogPositive q11EdgeS001G003082P01LogValue q11EdgeS001G003082P01LogK_exact q11EdgeS001G003082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082P01LogArgument = N3.frac (100831327161229826937694649840123413825649) (24468486772532885033823204042979506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24468486772532885033823204042979506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24468486772532885033823204042979506249999 rfl
  have hInt7 : (0 : Int) * 24468486772532885033823204042979506250000 < (100831327161229826937694649840123413825649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100831327161229826937694649840123413825648 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G003082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G003082P01LogPositive.lo = N3.frac (1556977797109) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G003082P01LogPositive.hi = N3.frac (1556977797111) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G003082P01LogValue.lo = N3.frac (1556977797109) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G003082P01LogValue.hi = N3.frac (1556977797111) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1556977797109 : Int) * 1099511627776 = (1556977797109 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G003082P01LogPositive.lo = q11EdgeS001G003082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1556977797111 : Int) * 1099511627776 = (1556977797111 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G003082P01LogPositive.hi = q11EdgeS001G003082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G003082P01AtanMagnitude : Rat := ((317314833309186778343 : Rat) / 11942517456250000000)
def q11EdgeS001G003082P01AtanReduced : Rat := ((11942517456250000000 : Rat) / 317314833309186778343)
def q11EdgeS001G003082P01AtanRatio : Rat := ((11942517456250000000 : Rat) / 317314833309186778343)
def q11EdgeS001G003082P01AtanDown : Rat := ((5172676877 : Rat) / 137438953472)
def q11EdgeS001G003082P01AtanUp : Rat := ((41381415017 : Rat) / 1099511627776)
def q11EdgeS001G003082P01AtanIndex : Nat := 0
theorem q11EdgeS001G003082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G003082P01AtanArgument = q11EdgeS001G003082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS001G003082P01AtanArgument = N3.frac (317314833309186778343) (11942517456250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (11942517456250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11942517456249999999 rfl
  have hInt5 : (0 : Int) * 11942517456250000000 ≤ (317314833309186778343 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 317314833309186778343 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G003082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G003082P01AtanMagnitude = N3.frac (317314833309186778343) (11942517456250000000) := rfl
  have hInt8 : (11942517456250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11942517456250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (317314833309186778343 : Int) * 11942517456250000000 = (317314833309186778343 : Int) * 11942517456250000000 := rfl
  have hBridge11 : q11EdgeS001G003082P01AtanArgument = q11EdgeS001G003082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G003082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS001G003082P01AtanMagnitude = q11EdgeS001G003082P01AtanReduced := by
  have hBridge1 : q11EdgeS001G003082P01AtanMagnitude = N3.frac (317314833309186778343) (11942517456250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (11942517456250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11942517456249999999 rfl
  have hInt5 : (1 : Int) * 11942517456250000000 < (317314833309186778343 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 305372315852936778342 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G003082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (11942517456250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (317314833309186778343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (317314833309186778343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 11942517456250000000 * (317314833309186778343 : Int) = (11942517456250000000 : Int) * 1 * (317314833309186778343 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G003082P01AtanMagnitude) = N3.frac (11942517456250000000) (317314833309186778343) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G003082P01AtanReduced = N3.frac (11942517456250000000) (317314833309186778343) := rfl
  have hInt14 : (317314833309186778343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (317314833309186778343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11942517456250000000 : Int) * 317314833309186778343 = (11942517456250000000 : Int) * 317314833309186778343 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G003082P01AtanMagnitude) = q11EdgeS001G003082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G003082P01AtanIndex_exact : atIdx q11EdgeS001G003082P01AtanReduced = q11EdgeS001G003082P01AtanIndex := by
  have hBridge1 : q11EdgeS001G003082P01AtanReduced = N3.frac (11942517456250000000) (317314833309186778343) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (317314833309186778343 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 317314833309186778342 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (11942517456250000000 : Int) * 8 < (1 : Int) * 317314833309186778343 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221774693659186778342 rfl
  have hBridge13 : q11EdgeS001G003082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G003082P01AtanIndex]
theorem q11EdgeS001G003082P01AtanRatio_exact : (q11EdgeS001G003082P01AtanReduced - (q11EdgeS001G003082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS001G003082P01AtanReduced * ((q11EdgeS001G003082P01AtanIndex : Rat) / 4)) = q11EdgeS001G003082P01AtanRatio := by
  have hBridge1 : q11EdgeS001G003082P01AtanReduced = N3.frac (11942517456250000000) (317314833309186778343) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G003082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G003082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G003082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G003082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (317314833309186778343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (317314833309186778343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((11942517456250000000 : Int) * 1 - (0 : Int) * 317314833309186778343) * (317314833309186778343 : Int) = (11942517456250000000 : Int) * 317314833309186778343 * 1 := rfl
  have hBridge16 : (q11EdgeS001G003082P01AtanReduced - ((q11EdgeS001G003082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (11942517456250000000) (317314833309186778343) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (317314833309186778343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11942517456250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 317314833309186778343 * 1 := rfl
  have hBridge22 : (q11EdgeS001G003082P01AtanReduced * ((q11EdgeS001G003082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G003082P01AtanReduced * ((q11EdgeS001G003082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (317314833309186778343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (317314833309186778343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (11942517456250000000 : Int) * 1 * (317314833309186778343 : Int) = (11942517456250000000 : Int) * 317314833309186778343 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G003082P01AtanReduced - ((q11EdgeS001G003082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G003082P01AtanReduced * ((q11EdgeS001G003082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (11942517456250000000) (317314833309186778343) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G003082P01AtanRatio = N3.frac (11942517456250000000) (317314833309186778343) := rfl
  have hInt35 : (317314833309186778343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (317314833309186778343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (11942517456250000000 : Int) * 317314833309186778343 = (11942517456250000000 : Int) * 317314833309186778343 := rfl
  have hBridge38 : ((q11EdgeS001G003082P01AtanReduced - ((q11EdgeS001G003082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G003082P01AtanReduced * ((q11EdgeS001G003082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G003082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G003082P01AtanDown_exact : rdn q11EdgeS001G003082P01AtanRatio = q11EdgeS001G003082P01AtanDown := by
  have hBridge1 : q11EdgeS001G003082P01AtanRatio = N3.frac (11942517456250000000) (317314833309186778343) := rfl
  have hInt2 : 0 < (317314833309186778343 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (41381415016 : Int) * 317314833309186778343 ≤ (11942517456250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 164413644728316201512 rfl
  have hInt4 : (11942517456250000000 : Int) * 1099511627776 < ((41381415016 : Int)+1) * 317314833309186778343 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 152901188580870576830 rfl
  have hBridge5 : (rdn q11EdgeS001G003082P01AtanRatio) = N3.frac (41381415016) 1099511627776 := root129_rdn_cert (41381415016 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G003082P01AtanDown = N3.frac (5172676877) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (41381415016 : Int) * 137438953472 = (5172676877 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G003082P01AtanRatio) = q11EdgeS001G003082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G003082P01AtanUp_exact : rup q11EdgeS001G003082P01AtanRatio = q11EdgeS001G003082P01AtanUp := by
  have hBridge1 : q11EdgeS001G003082P01AtanRatio = N3.frac (11942517456250000000) (317314833309186778343) := rfl
  have hInt2 : 0 < (317314833309186778343 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((41381415017 : Int)-1) * 317314833309186778343 < (11942517456250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 164413644728316201511 rfl
  have hInt4 : (11942517456250000000 : Int) * 1099511627776 ≤ (41381415017 : Int) * 317314833309186778343 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 152901188580870576831 rfl
  have hBridge5 : (rup q11EdgeS001G003082P01AtanRatio) = N3.frac (41381415017) 1099511627776 := root129_rup_cert (41381415017 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G003082P01AtanUp = N3.frac (41381415017) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (41381415017 : Int) * 1099511627776 = (41381415017 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G003082P01AtanRatio) = q11EdgeS001G003082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G003082P01AtanH0 : Rat := ((8329073674246770457519339897225555521920525326432996557066178430636252806355762869155974628119170576562154650803117 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS001G003082P01AtanH1 : Rat := ((146923685898614443245125327995624013369953987126113612565505839814539957353675993646542016667 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS001G003082P01AtanH2 : Rat := ((4666090161378515977252096685728870245275598756056070911178435932975197 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS001G003082P01AtanH3 : Rat := ((35285508340287581878540938137719770853470535855 : Rat) / (693 * 2 ^ 148))
def q11EdgeS001G003082P01AtanH4 : Rat := ((207543315971599735144463 : Rat) / (99 * 2 ^ 74))
def q11EdgeS001G003082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G003082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G003082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G003082P01AtanP1 : Rat := ((26756586073850473129 : Rat) / (1 * 2 ^ 74))
def q11EdgeS001G003082P01AtanP2 : Rat := ((715914898327369076287447569377151050641 : Rat) / (1 * 2 ^ 148))
def q11EdgeS001G003082P01AtanP3 : Rat := ((19155438598648160805001788624162406323749928557937288725689 : Rat) / (1 * 2 ^ 222))
def q11EdgeS001G003082P01AtanP4 : Rat := ((512534141647087201824535002731278702354002474298378821879345598457610146510881 : Rat) / (1 * 2 ^ 296))
def q11EdgeS001G003082P01AtanP5 : Rat := ((13713663876767359220520820910052315481629509063781611381965330442315802638589149382725570396616649 : Rat) / (1 * 2 ^ 370))
def q11EdgeS001G003082P01AtanP6 : Rat := ((366930827906579814608104138969776313686191229863162922408400051486392003498286361418938913676069151356849709488524721 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS001G003082P01AtanH6_exact : hsum (-q11EdgeS001G003082P01AtanDown ^ 2) 6 0 = q11EdgeS001G003082P01AtanH6 := by
  have hBridge1 : q11EdgeS001G003082P01AtanDown = N3.frac (5172676877) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5172676877 : Int) * (5172676877 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (26756586073850473129 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G003082P01AtanDown * q11EdgeS001G003082P01AtanDown) = N3.frac (26756586073850473129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P01AtanDown ^ 2) = (q11EdgeS001G003082P01AtanDown * q11EdgeS001G003082P01AtanDown) := pow_two q11EdgeS001G003082P01AtanDown
  have hBridge8 : (q11EdgeS001G003082P01AtanDown ^ 2) = N3.frac (26756586073850473129) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082P01AtanDown ^ 2)) = N3.frac (-26756586073850473129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (26756586073850473129) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G003082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G003082P01AtanH5_exact : hsum (-q11EdgeS001G003082P01AtanDown ^ 2) 5 1 = q11EdgeS001G003082P01AtanH5 := by
  have hBridge1 : q11EdgeS001G003082P01AtanDown = N3.frac (5172676877) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5172676877 : Int) * (5172676877 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (26756586073850473129 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G003082P01AtanDown * q11EdgeS001G003082P01AtanDown) = N3.frac (26756586073850473129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P01AtanDown ^ 2) = (q11EdgeS001G003082P01AtanDown * q11EdgeS001G003082P01AtanDown) := pow_two q11EdgeS001G003082P01AtanDown
  have hBridge8 : (q11EdgeS001G003082P01AtanDown ^ 2) = N3.frac (26756586073850473129) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082P01AtanDown ^ 2)) = N3.frac (-26756586073850473129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (26756586073850473129) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-26756586073850473129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G003082P01AtanDown ^ 2)) * q11EdgeS001G003082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G003082P01AtanDown ^ 2)) * q11EdgeS001G003082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G003082P01AtanDown ^ 2)) * q11EdgeS001G003082P01AtanH6)) = q11EdgeS001G003082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082P01AtanDown ^ 2) 5 0 q11EdgeS001G003082P01AtanH6 q11EdgeS001G003082P01AtanH5 q11EdgeS001G003082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_49f795bdb62a4291 : q11EdgeS001G003082P01AtanH4 = N3.frac (207543315971599735144463) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G003082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P01AtanH4_exact : hsum (-q11EdgeS001G003082P01AtanDown ^ 2) 4 2 = q11EdgeS001G003082P01AtanH4 := by
  have hBridge1 : q11EdgeS001G003082P01AtanDown = N3.frac (5172676877) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5172676877 : Int) * (5172676877 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (26756586073850473129 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G003082P01AtanDown * q11EdgeS001G003082P01AtanDown) = N3.frac (26756586073850473129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P01AtanDown ^ 2) = (q11EdgeS001G003082P01AtanDown * q11EdgeS001G003082P01AtanDown) := pow_two q11EdgeS001G003082P01AtanDown
  have hBridge8 : (q11EdgeS001G003082P01AtanDown ^ 2) = N3.frac (26756586073850473129) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082P01AtanDown ^ 2)) = N3.frac (-26756586073850473129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (26756586073850473129) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082P01AtanH4 = N3.frac (207543315971599735144463) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_49f795bdb62a4291
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-26756586073850473129 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-26756586073850473129 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G003082P01AtanDown ^ 2)) * q11EdgeS001G003082P01AtanH5) = N3.frac (-26756586073850473129) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-26756586073850473129 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207543315971599735144463 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G003082P01AtanDown ^ 2)) * q11EdgeS001G003082P01AtanH5)) = N3.frac (207543315971599735144463) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207543315971599735144463 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207543315971599735144463 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G003082P01AtanDown ^ 2)) * q11EdgeS001G003082P01AtanH5)) = q11EdgeS001G003082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082P01AtanDown ^ 2) 4 1 q11EdgeS001G003082P01AtanH5 q11EdgeS001G003082P01AtanH4 q11EdgeS001G003082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_553477fc8e830bfc : q11EdgeS001G003082P01AtanH3 = N3.frac (35285508340287581878540938137719770853470535855) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G003082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P01AtanH3_exact : hsum (-q11EdgeS001G003082P01AtanDown ^ 2) 3 3 = q11EdgeS001G003082P01AtanH3 := by
  have hBridge1 : q11EdgeS001G003082P01AtanDown = N3.frac (5172676877) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5172676877 : Int) * (5172676877 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (26756586073850473129 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G003082P01AtanDown * q11EdgeS001G003082P01AtanDown) = N3.frac (26756586073850473129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P01AtanDown ^ 2) = (q11EdgeS001G003082P01AtanDown * q11EdgeS001G003082P01AtanDown) := pow_two q11EdgeS001G003082P01AtanDown
  have hBridge8 : (q11EdgeS001G003082P01AtanDown ^ 2) = N3.frac (26756586073850473129) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082P01AtanDown ^ 2)) = N3.frac (-26756586073850473129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (26756586073850473129) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082P01AtanH3 = N3.frac (35285508340287581878540938137719770853470535855) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_553477fc8e830bfc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082P01AtanH4 = N3.frac (207543315971599735144463) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_49f795bdb62a4291
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-26756586073850473129 : Int) * (207543315971599735144463 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-5553150597846453950234229450747681714634727 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G003082P01AtanDown ^ 2)) * q11EdgeS001G003082P01AtanH4) = N3.frac (-5553150597846453950234229450747681714634727) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-5553150597846453950234229450747681714634727 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35285508340287581878540938137719770853470535855 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G003082P01AtanDown ^ 2)) * q11EdgeS001G003082P01AtanH4)) = N3.frac (35285508340287581878540938137719770853470535855) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35285508340287581878540938137719770853470535855 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35285508340287581878540938137719770853470535855 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G003082P01AtanDown ^ 2)) * q11EdgeS001G003082P01AtanH4)) = q11EdgeS001G003082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082P01AtanDown ^ 2) 3 2 q11EdgeS001G003082P01AtanH4 q11EdgeS001G003082P01AtanH3 q11EdgeS001G003082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ec6d1b9625d78965 : q11EdgeS001G003082P01AtanH2 = N3.frac (4666090161378515977252096685728870245275598756056070911178435932975197) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G003082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P01AtanH2_exact : hsum (-q11EdgeS001G003082P01AtanDown ^ 2) 2 4 = q11EdgeS001G003082P01AtanH2 := by
  have hBridge1 : q11EdgeS001G003082P01AtanDown = N3.frac (5172676877) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5172676877 : Int) * (5172676877 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (26756586073850473129 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G003082P01AtanDown * q11EdgeS001G003082P01AtanDown) = N3.frac (26756586073850473129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P01AtanDown ^ 2) = (q11EdgeS001G003082P01AtanDown * q11EdgeS001G003082P01AtanDown) := pow_two q11EdgeS001G003082P01AtanDown
  have hBridge8 : (q11EdgeS001G003082P01AtanDown ^ 2) = N3.frac (26756586073850473129) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082P01AtanDown ^ 2)) = N3.frac (-26756586073850473129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (26756586073850473129) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082P01AtanH2 = N3.frac (4666090161378515977252096685728870245275598756056070911178435932975197) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_ec6d1b9625d78965
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082P01AtanH3 = N3.frac (35285508340287581878540938137719770853470535855) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_553477fc8e830bfc
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-26756586073850473129 : Int) * (35285508340287581878540938137719770853470535855 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-944119741066473434792735619456153786407303029816654234552908540295 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G003082P01AtanDown ^ 2)) * q11EdgeS001G003082P01AtanH3) = N3.frac (-944119741066473434792735619456153786407303029816654234552908540295) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-944119741066473434792735619456153786407303029816654234552908540295 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4666090161378515977252096685728870245275598756056070911178435932975197 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G003082P01AtanDown ^ 2)) * q11EdgeS001G003082P01AtanH3)) = N3.frac (4666090161378515977252096685728870245275598756056070911178435932975197) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4666090161378515977252096685728870245275598756056070911178435932975197 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4666090161378515977252096685728870245275598756056070911178435932975197 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G003082P01AtanDown ^ 2)) * q11EdgeS001G003082P01AtanH3)) = q11EdgeS001G003082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082P01AtanDown ^ 2) 2 3 q11EdgeS001G003082P01AtanH3 q11EdgeS001G003082P01AtanH2 q11EdgeS001G003082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b3834eebfc309cac : q11EdgeS001G003082P01AtanH1 = N3.frac (146923685898614443245125327995624013369953987126113612565505839814539957353675993646542016667) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G003082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P01AtanH1_exact : hsum (-q11EdgeS001G003082P01AtanDown ^ 2) 1 5 = q11EdgeS001G003082P01AtanH1 := by
  have hBridge1 : q11EdgeS001G003082P01AtanDown = N3.frac (5172676877) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5172676877 : Int) * (5172676877 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (26756586073850473129 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G003082P01AtanDown * q11EdgeS001G003082P01AtanDown) = N3.frac (26756586073850473129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P01AtanDown ^ 2) = (q11EdgeS001G003082P01AtanDown * q11EdgeS001G003082P01AtanDown) := pow_two q11EdgeS001G003082P01AtanDown
  have hBridge8 : (q11EdgeS001G003082P01AtanDown ^ 2) = N3.frac (26756586073850473129) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082P01AtanDown ^ 2)) = N3.frac (-26756586073850473129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (26756586073850473129) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082P01AtanH1 = N3.frac (146923685898614443245125327995624013369953987126113612565505839814539957353675993646542016667) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_b3834eebfc309cac
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082P01AtanH2 = N3.frac (4666090161378515977252096685728870245275598756056070911178435932975197) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_ec6d1b9625d78965
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-26756586073850473129 : Int) * (4666090161378515977252096685728870245275598756056070911178435932975197 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-124848643031271107378095136427972630948887541646160527290548873229442722989874831071981413 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G003082P01AtanDown ^ 2)) * q11EdgeS001G003082P01AtanH2) = N3.frac (-124848643031271107378095136427972630948887541646160527290548873229442722989874831071981413) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-124848643031271107378095136427972630948887541646160527290548873229442722989874831071981413 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146923685898614443245125327995624013369953987126113612565505839814539957353675993646542016667 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G003082P01AtanDown ^ 2)) * q11EdgeS001G003082P01AtanH2)) = N3.frac (146923685898614443245125327995624013369953987126113612565505839814539957353675993646542016667) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146923685898614443245125327995624013369953987126113612565505839814539957353675993646542016667 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146923685898614443245125327995624013369953987126113612565505839814539957353675993646542016667 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G003082P01AtanDown ^ 2)) * q11EdgeS001G003082P01AtanH2)) = q11EdgeS001G003082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082P01AtanDown ^ 2) 1 4 q11EdgeS001G003082P01AtanH2 q11EdgeS001G003082P01AtanH1 q11EdgeS001G003082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f34e7944eb6bec12 : q11EdgeS001G003082P01AtanH0 = N3.frac (8329073674246770457519339897225555521920525326432996557066178430636252806355762869155974628119170576562154650803117) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G003082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P01AtanH0_exact : hsum (-q11EdgeS001G003082P01AtanDown ^ 2) 0 6 = q11EdgeS001G003082P01AtanH0 := by
  have hBridge1 : q11EdgeS001G003082P01AtanDown = N3.frac (5172676877) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5172676877 : Int) * (5172676877 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (26756586073850473129 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G003082P01AtanDown * q11EdgeS001G003082P01AtanDown) = N3.frac (26756586073850473129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P01AtanDown ^ 2) = (q11EdgeS001G003082P01AtanDown * q11EdgeS001G003082P01AtanDown) := pow_two q11EdgeS001G003082P01AtanDown
  have hBridge8 : (q11EdgeS001G003082P01AtanDown ^ 2) = N3.frac (26756586073850473129) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082P01AtanDown ^ 2)) = N3.frac (-26756586073850473129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (26756586073850473129) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082P01AtanH0 = N3.frac (8329073674246770457519339897225555521920525326432996557066178430636252806355762869155974628119170576562154650803117) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_f34e7944eb6bec12
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082P01AtanH1 = N3.frac (146923685898614443245125327995624013369953987126113612565505839814539957353675993646542016667) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_b3834eebfc309cac
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-26756586073850473129 : Int) * (146923685898614443245125327995624013369953987126113612565505839814539957353675993646542016667 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-3931176248033648348999577078498545132776466301547675382603102915469968194886225604183609989730344787635753641043 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G003082P01AtanDown ^ 2)) * q11EdgeS001G003082P01AtanH1) = N3.frac (-3931176248033648348999577078498545132776466301547675382603102915469968194886225604183609989730344787635753641043) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-3931176248033648348999577078498545132776466301547675382603102915469968194886225604183609989730344787635753641043 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8329073674246770457519339897225555521920525326432996557066178430636252806355762869155974628119170576562154650803117 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G003082P01AtanDown ^ 2)) * q11EdgeS001G003082P01AtanH1)) = N3.frac (8329073674246770457519339897225555521920525326432996557066178430636252806355762869155974628119170576562154650803117) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8329073674246770457519339897225555521920525326432996557066178430636252806355762869155974628119170576562154650803117 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8329073674246770457519339897225555521920525326432996557066178430636252806355762869155974628119170576562154650803117 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G003082P01AtanDown ^ 2)) * q11EdgeS001G003082P01AtanH1)) = q11EdgeS001G003082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082P01AtanDown ^ 2) 0 5 q11EdgeS001G003082P01AtanH1 q11EdgeS001G003082P01AtanH0 q11EdgeS001G003082P01AtanH1_exact hBridge33
theorem q11EdgeS001G003082P01AtanP0_exact : (q11EdgeS001G003082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G003082P01AtanP0 := by
  have hBridge1 : q11EdgeS001G003082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G003082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4e675db05f3f084f : q11EdgeS001G003082P01AtanP1 = N3.frac (26756586073850473129) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G003082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P01AtanP1_exact : (q11EdgeS001G003082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G003082P01AtanP1 := by
  have hBridge1 : q11EdgeS001G003082P01AtanP1 = N3.frac (26756586073850473129) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_4e675db05f3f084f
  have hBridge2 : q11EdgeS001G003082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G003082P01AtanDown = N3.frac (5172676877) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5172676877 : Int) * (5172676877 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (26756586073850473129 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G003082P01AtanDown * q11EdgeS001G003082P01AtanDown) = N3.frac (26756586073850473129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P01AtanDown ^ 2) = (q11EdgeS001G003082P01AtanDown * q11EdgeS001G003082P01AtanDown) := pow_two q11EdgeS001G003082P01AtanDown
  have hBridge10 : (q11EdgeS001G003082P01AtanDown ^ 2) = N3.frac (26756586073850473129) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (26756586073850473129 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (26756586073850473129 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082P01AtanP0 * (q11EdgeS001G003082P01AtanDown ^ 2)) = N3.frac (26756586073850473129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26756586073850473129 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (26756586073850473129 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082P01AtanP0 * (q11EdgeS001G003082P01AtanDown ^ 2)) = q11EdgeS001G003082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P01AtanDown ^ 2) 0 q11EdgeS001G003082P01AtanP0 q11EdgeS001G003082P01AtanP1 q11EdgeS001G003082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4dddc3f98588945f : q11EdgeS001G003082P01AtanP2 = N3.frac (715914898327369076287447569377151050641) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G003082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P01AtanP2_exact : (q11EdgeS001G003082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G003082P01AtanP2 := by
  have hBridge1 : q11EdgeS001G003082P01AtanP2 = N3.frac (715914898327369076287447569377151050641) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_4dddc3f98588945f
  have hBridge2 : q11EdgeS001G003082P01AtanP1 = N3.frac (26756586073850473129) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_4e675db05f3f084f
  have hBridge3 : q11EdgeS001G003082P01AtanDown = N3.frac (5172676877) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5172676877 : Int) * (5172676877 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (26756586073850473129 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G003082P01AtanDown * q11EdgeS001G003082P01AtanDown) = N3.frac (26756586073850473129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P01AtanDown ^ 2) = (q11EdgeS001G003082P01AtanDown * q11EdgeS001G003082P01AtanDown) := pow_two q11EdgeS001G003082P01AtanDown
  have hBridge10 : (q11EdgeS001G003082P01AtanDown ^ 2) = N3.frac (26756586073850473129) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26756586073850473129 : Int) * (26756586073850473129 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (715914898327369076287447569377151050641 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082P01AtanP1 * (q11EdgeS001G003082P01AtanDown ^ 2)) = N3.frac (715914898327369076287447569377151050641) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (715914898327369076287447569377151050641 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (715914898327369076287447569377151050641 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082P01AtanP1 * (q11EdgeS001G003082P01AtanDown ^ 2)) = q11EdgeS001G003082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P01AtanDown ^ 2) 1 q11EdgeS001G003082P01AtanP1 q11EdgeS001G003082P01AtanP2 q11EdgeS001G003082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_89df15a5f229b108 : q11EdgeS001G003082P01AtanP3 = N3.frac (19155438598648160805001788624162406323749928557937288725689) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G003082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P01AtanP3_exact : (q11EdgeS001G003082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G003082P01AtanP3 := by
  have hBridge1 : q11EdgeS001G003082P01AtanP3 = N3.frac (19155438598648160805001788624162406323749928557937288725689) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_89df15a5f229b108
  have hBridge2 : q11EdgeS001G003082P01AtanP2 = N3.frac (715914898327369076287447569377151050641) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_4dddc3f98588945f
  have hBridge3 : q11EdgeS001G003082P01AtanDown = N3.frac (5172676877) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5172676877 : Int) * (5172676877 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (26756586073850473129 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G003082P01AtanDown * q11EdgeS001G003082P01AtanDown) = N3.frac (26756586073850473129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P01AtanDown ^ 2) = (q11EdgeS001G003082P01AtanDown * q11EdgeS001G003082P01AtanDown) := pow_two q11EdgeS001G003082P01AtanDown
  have hBridge10 : (q11EdgeS001G003082P01AtanDown ^ 2) = N3.frac (26756586073850473129) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (715914898327369076287447569377151050641 : Int) * (26756586073850473129 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (19155438598648160805001788624162406323749928557937288725689 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082P01AtanP2 * (q11EdgeS001G003082P01AtanDown ^ 2)) = N3.frac (19155438598648160805001788624162406323749928557937288725689) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19155438598648160805001788624162406323749928557937288725689 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (19155438598648160805001788624162406323749928557937288725689 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082P01AtanP2 * (q11EdgeS001G003082P01AtanDown ^ 2)) = q11EdgeS001G003082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P01AtanDown ^ 2) 2 q11EdgeS001G003082P01AtanP2 q11EdgeS001G003082P01AtanP3 q11EdgeS001G003082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_62ec7463d9160119 : q11EdgeS001G003082P01AtanP4 = N3.frac (512534141647087201824535002731278702354002474298378821879345598457610146510881) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G003082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P01AtanP4_exact : (q11EdgeS001G003082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G003082P01AtanP4 := by
  have hBridge1 : q11EdgeS001G003082P01AtanP4 = N3.frac (512534141647087201824535002731278702354002474298378821879345598457610146510881) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_62ec7463d9160119
  have hBridge2 : q11EdgeS001G003082P01AtanP3 = N3.frac (19155438598648160805001788624162406323749928557937288725689) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_89df15a5f229b108
  have hBridge3 : q11EdgeS001G003082P01AtanDown = N3.frac (5172676877) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5172676877 : Int) * (5172676877 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (26756586073850473129 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G003082P01AtanDown * q11EdgeS001G003082P01AtanDown) = N3.frac (26756586073850473129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P01AtanDown ^ 2) = (q11EdgeS001G003082P01AtanDown * q11EdgeS001G003082P01AtanDown) := pow_two q11EdgeS001G003082P01AtanDown
  have hBridge10 : (q11EdgeS001G003082P01AtanDown ^ 2) = N3.frac (26756586073850473129) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19155438598648160805001788624162406323749928557937288725689 : Int) * (26756586073850473129 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (512534141647087201824535002731278702354002474298378821879345598457610146510881 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082P01AtanP3 * (q11EdgeS001G003082P01AtanDown ^ 2)) = N3.frac (512534141647087201824535002731278702354002474298378821879345598457610146510881) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (512534141647087201824535002731278702354002474298378821879345598457610146510881 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (512534141647087201824535002731278702354002474298378821879345598457610146510881 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082P01AtanP3 * (q11EdgeS001G003082P01AtanDown ^ 2)) = q11EdgeS001G003082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P01AtanDown ^ 2) 3 q11EdgeS001G003082P01AtanP3 q11EdgeS001G003082P01AtanP4 q11EdgeS001G003082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_648d4e030ecb865d : q11EdgeS001G003082P01AtanP5 = N3.frac (13713663876767359220520820910052315481629509063781611381965330442315802638589149382725570396616649) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G003082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P01AtanP5_exact : (q11EdgeS001G003082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G003082P01AtanP5 := by
  have hBridge1 : q11EdgeS001G003082P01AtanP5 = N3.frac (13713663876767359220520820910052315481629509063781611381965330442315802638589149382725570396616649) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_648d4e030ecb865d
  have hBridge2 : q11EdgeS001G003082P01AtanP4 = N3.frac (512534141647087201824535002731278702354002474298378821879345598457610146510881) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_62ec7463d9160119
  have hBridge3 : q11EdgeS001G003082P01AtanDown = N3.frac (5172676877) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5172676877 : Int) * (5172676877 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (26756586073850473129 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G003082P01AtanDown * q11EdgeS001G003082P01AtanDown) = N3.frac (26756586073850473129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P01AtanDown ^ 2) = (q11EdgeS001G003082P01AtanDown * q11EdgeS001G003082P01AtanDown) := pow_two q11EdgeS001G003082P01AtanDown
  have hBridge10 : (q11EdgeS001G003082P01AtanDown ^ 2) = N3.frac (26756586073850473129) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (512534141647087201824535002731278702354002474298378821879345598457610146510881 : Int) * (26756586073850473129 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (13713663876767359220520820910052315481629509063781611381965330442315802638589149382725570396616649 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082P01AtanP4 * (q11EdgeS001G003082P01AtanDown ^ 2)) = N3.frac (13713663876767359220520820910052315481629509063781611381965330442315802638589149382725570396616649) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13713663876767359220520820910052315481629509063781611381965330442315802638589149382725570396616649 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (13713663876767359220520820910052315481629509063781611381965330442315802638589149382725570396616649 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082P01AtanP4 * (q11EdgeS001G003082P01AtanDown ^ 2)) = q11EdgeS001G003082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P01AtanDown ^ 2) 4 q11EdgeS001G003082P01AtanP4 q11EdgeS001G003082P01AtanP5 q11EdgeS001G003082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f3f10d79d75b3300 : q11EdgeS001G003082P01AtanP6 = N3.frac (366930827906579814608104138969776313686191229863162922408400051486392003498286361418938913676069151356849709488524721) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS001G003082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P01AtanP6_exact : (q11EdgeS001G003082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G003082P01AtanP6 := by
  have hBridge1 : q11EdgeS001G003082P01AtanP6 = N3.frac (366930827906579814608104138969776313686191229863162922408400051486392003498286361418938913676069151356849709488524721) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_f3f10d79d75b3300
  have hBridge2 : q11EdgeS001G003082P01AtanP5 = N3.frac (13713663876767359220520820910052315481629509063781611381965330442315802638589149382725570396616649) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_648d4e030ecb865d
  have hBridge3 : q11EdgeS001G003082P01AtanDown = N3.frac (5172676877) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5172676877 : Int) * (5172676877 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (26756586073850473129 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G003082P01AtanDown * q11EdgeS001G003082P01AtanDown) = N3.frac (26756586073850473129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P01AtanDown ^ 2) = (q11EdgeS001G003082P01AtanDown * q11EdgeS001G003082P01AtanDown) := pow_two q11EdgeS001G003082P01AtanDown
  have hBridge10 : (q11EdgeS001G003082P01AtanDown ^ 2) = N3.frac (26756586073850473129) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13713663876767359220520820910052315481629509063781611381965330442315802638589149382725570396616649 : Int) * (26756586073850473129 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (366930827906579814608104138969776313686191229863162922408400051486392003498286361418938913676069151356849709488524721 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082P01AtanP5 * (q11EdgeS001G003082P01AtanDown ^ 2)) = N3.frac (366930827906579814608104138969776313686191229863162922408400051486392003498286361418938913676069151356849709488524721) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (366930827906579814608104138969776313686191229863162922408400051486392003498286361418938913676069151356849709488524721 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (366930827906579814608104138969776313686191229863162922408400051486392003498286361418938913676069151356849709488524721 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082P01AtanP5 * (q11EdgeS001G003082P01AtanDown ^ 2)) = q11EdgeS001G003082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P01AtanDown ^ 2) 5 q11EdgeS001G003082P01AtanP5 q11EdgeS001G003082P01AtanP6 q11EdgeS001G003082P01AtanP5_exact hBridge19
def q11EdgeS001G003082P01AtanSeries : QI := ⟨((10579742197493946541088834067916502265962885458602519441339455552626726873898135060715824054942472351971352602490512361845374749227935854464096986523 : Rat) / (45045 * 2 ^ 481)), ((10579742197749731322491259779840571505450252257752039004138297305219692812627663355385554797626548325174113548040060026034346303460606966743405763173 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS001G003082P01AtanShifted : QI := ⟨((10579742197493946541088834067916502265962885458602519441339455552626726873898135060715824054942472351971352602490512361845374749227935854464096986523 : Rat) / (45045 * 2 ^ 481)), ((10579742197749731322491259779840571505450252257752039004138297305219692812627663355385554797626548325174113548040060026034346303460606966743405763173 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS001G003082P01AtanPositive : QI := ⟨((8224265835714728679308732850448029458342528461202417549556272702799729785929233336385284118414741742401306787218480311027553281741295586423478052857670395221606639 : Rat) / (859165191650390625 * 2 ^ 481)), ((8224265835719607386866575435943289848435630101356490336368545686082894805796825872303195255851330781188880655582327998226152440893446860638462246989421177389350673 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS001G003082P01AtanValue : QI := ⟨((1685746933247 : Rat) / 1099511627776), ((1685746933249 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_9deb5a9deb2d95cb : q11EdgeS001G003082P01AtanSeries.lo = N3.frac (10579742197493946541088834067916502265962885458602519441339455552626726873898135060715824054942472351971352602490512361845374749227935854464096986523) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G003082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b2f1b3869c07b5f4 : q11EdgeS001G003082P01AtanSeries.hi = N3.frac (10579742197749731322491259779840571505450252257752039004138297305219692812627663355385554797626548325174113548040060026034346303460606966743405763173) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G003082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P01AtanSeries_exact : atser q11EdgeS001G003082P01AtanRatio = q11EdgeS001G003082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G003082P01AtanRatio q11EdgeS001G003082P01AtanDown q11EdgeS001G003082P01AtanUp q11EdgeS001G003082P01AtanH0 q11EdgeS001G003082P01AtanP6 q11EdgeS001G003082P01AtanSeries
    q11EdgeS001G003082P01AtanDown_exact q11EdgeS001G003082P01AtanUp_exact q11EdgeS001G003082P01AtanH0_exact q11EdgeS001G003082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082P01AtanDown = N3.frac (5172676877) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G003082P01AtanUp = N3.frac (41381415017) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G003082P01AtanH0 = N3.frac (8329073674246770457519339897225555521920525326432996557066178430636252806355762869155974628119170576562154650803117) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_f34e7944eb6bec12
  have hBridge7 : q11EdgeS001G003082P01AtanP6 = N3.frac (366930827906579814608104138969776313686191229863162922408400051486392003498286361418938913676069151356849709488524721) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_f3f10d79d75b3300
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (5172676877 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5172676877 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G003082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (5172676877 : Int) * (8329073674246770457519339897225555521920525326432996557066178430636252806355762869155974628119170576562154650803117 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (43083606801605699937537000266682187501717967987732838180556832126908293289362813228978286465270707641801815515507292785425609 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G003082P01AtanDown * q11EdgeS001G003082P01AtanH0) = N3.frac (43083606801605699937537000266682187501717967987732838180556832126908293289362813228978286465270707641801815515507292785425609) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (5172676877 : Int) * (366930827906579814608104138969776313686191229863162922408400051486392003498286361418938913676069151356849709488524721 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (1898014608970831723178287096456956539666860008913374722825676096889269396653288970836210228647701967476589667835459321159576317 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G003082P01AtanDown * q11EdgeS001G003082P01AtanP6) = N3.frac (1898014608970831723178287096456956539666860008913374722825676096889269396653288970836210228647701967476589667835459321159576317) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1898014608970831723178287096456956539666860008913374722825676096889269396653288970836210228647701967476589667835459321159576317 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (1898014608970831723178287096456956539666860008913374722825676096889269396653288970836210228647701967476589667835459321159576317 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G003082P01AtanDown * q11EdgeS001G003082P01AtanP6) / (13 : Rat)) = N3.frac (1898014608970831723178287096456956539666860008913374722825676096889269396653288970836210228647701967476589667835459321159576317) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((43083606801605699937537000266682187501717967987732838180556832126908293289362813228978286465270707641801815515507292785425609 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (1898014608970831723178287096456956539666860008913374722825676096889269396653288970836210228647701967476589667835459321159576317 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (10579742197493946541088834067916502265962885458602519441339455552626726873898135060715824054942472351971352602490512361845374749227935854464096986523 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G003082P01AtanDown * q11EdgeS001G003082P01AtanH0) - ((q11EdgeS001G003082P01AtanDown * q11EdgeS001G003082P01AtanP6) / (13 : Rat))) = N3.frac (10579742197493946541088834067916502265962885458602519441339455552626726873898135060715824054942472351971352602490512361845374749227935854464096986523) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((43083606801605699937537000266682187501717967987732838180556832126908293289362813228978286465270707641801815515507292785425609 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (1898014608970831723178287096456956539666860008913374722825676096889269396653288970836210228647701967476589667835459321159576317 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (10579742197493946554242075308084366107588415037049228261230795414396413703080070412158460973749764919866289487019086996458141147327668950099960863333 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G003082P01AtanDown * q11EdgeS001G003082P01AtanH0) + ((q11EdgeS001G003082P01AtanDown * q11EdgeS001G003082P01AtanP6) / (13 : Rat))) = N3.frac (10579742197493946554242075308084366107588415037049228261230795414396413703080070412158460973749764919866289487019086996458141147327668950099960863333) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((41381415017 : Int) * 137438953472 - (5172676877 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS001G003082P01AtanUp - q11EdgeS001G003082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((10579742197493946554242075308084366107588415037049228261230795414396413703080070412158460973749764919866289487019086996458141147327668950099960863333 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (10579742197749731322491259779840571505450252257752039004138297305219692812627663355385554797626548325174113548040060026034346303460606966743405763173 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G003082P01AtanDown * q11EdgeS001G003082P01AtanH0) + ((q11EdgeS001G003082P01AtanDown * q11EdgeS001G003082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G003082P01AtanUp - q11EdgeS001G003082P01AtanDown)) = N3.frac (10579742197749731322491259779840571505450252257752039004138297305219692812627663355385554797626548325174113548040060026034346303460606966743405763173) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G003082P01AtanSeries.lo = N3.frac (10579742197493946541088834067916502265962885458602519441339455552626726873898135060715824054942472351971352602490512361845374749227935854464096986523) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9deb5a9deb2d95cb
  have hBridge52 : q11EdgeS001G003082P01AtanSeries.hi = N3.frac (10579742197749731322491259779840571505450252257752039004138297305219692812627663355385554797626548325174113548040060026034346303460606966743405763173) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b2f1b3869c07b5f4
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (10579742197493946541088834067916502265962885458602519441339455552626726873898135060715824054942472351971352602490512361845374749227935854464096986523 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (10579742197493946541088834067916502265962885458602519441339455552626726873898135060715824054942472351971352602490512361845374749227935854464096986523 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G003082P01AtanDown * q11EdgeS001G003082P01AtanH0) - ((q11EdgeS001G003082P01AtanDown * q11EdgeS001G003082P01AtanP6) / (13 : Rat))) = q11EdgeS001G003082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (10579742197749731322491259779840571505450252257752039004138297305219692812627663355385554797626548325174113548040060026034346303460606966743405763173 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (10579742197749731322491259779840571505450252257752039004138297305219692812627663355385554797626548325174113548040060026034346303460606966743405763173 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G003082P01AtanDown * q11EdgeS001G003082P01AtanH0) + ((q11EdgeS001G003082P01AtanDown * q11EdgeS001G003082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G003082P01AtanUp - q11EdgeS001G003082P01AtanDown)) = q11EdgeS001G003082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d3a12816632983a8 : q11EdgeS001G003082P01AtanShifted.lo = N3.frac (10579742197493946541088834067916502265962885458602519441339455552626726873898135060715824054942472351971352602490512361845374749227935854464096986523) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G003082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d15d994d349351ee : q11EdgeS001G003082P01AtanShifted.hi = N3.frac (10579742197749731322491259779840571505450252257752039004138297305219692812627663355385554797626548325174113548040060026034346303460606966743405763173) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G003082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P01AtanShifted_exact : atanS q11EdgeS001G003082P01AtanReduced = q11EdgeS001G003082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G003082P01AtanReduced q11EdgeS001G003082P01AtanRatio q11EdgeS001G003082P01AtanIndex q11EdgeS001G003082P01AtanSeries q11EdgeS001G003082P01AtanShifted
    q11EdgeS001G003082P01AtanIndex_exact q11EdgeS001G003082P01AtanRatio_exact q11EdgeS001G003082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082P01AtanSeries.lo = N3.frac (10579742197493946541088834067916502265962885458602519441339455552626726873898135060715824054942472351971352602490512361845374749227935854464096986523) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9deb5a9deb2d95cb
  have hBridge5 : q11EdgeS001G003082P01AtanSeries.hi = N3.frac (10579742197749731322491259779840571505450252257752039004138297305219692812627663355385554797626548325174113548040060026034346303460606966743405763173) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b2f1b3869c07b5f4
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (10579742197493946541088834067916502265962885458602519441339455552626726873898135060715824054942472351971352602490512361845374749227935854464096986523 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (10579742197493946541088834067916502265962885458602519441339455552626726873898135060715824054942472351971352602490512361845374749227935854464096986523 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G003082P01AtanSeries.lo) = N3.frac (10579742197493946541088834067916502265962885458602519441339455552626726873898135060715824054942472351971352602490512361845374749227935854464096986523) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (10579742197749731322491259779840571505450252257752039004138297305219692812627663355385554797626548325174113548040060026034346303460606966743405763173 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (10579742197749731322491259779840571505450252257752039004138297305219692812627663355385554797626548325174113548040060026034346303460606966743405763173 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G003082P01AtanSeries.hi) = N3.frac (10579742197749731322491259779840571505450252257752039004138297305219692812627663355385554797626548325174113548040060026034346303460606966743405763173) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G003082P01AtanShifted.lo = N3.frac (10579742197493946541088834067916502265962885458602519441339455552626726873898135060715824054942472351971352602490512361845374749227935854464096986523) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d3a12816632983a8
  have hBridge17 : q11EdgeS001G003082P01AtanShifted.hi = N3.frac (10579742197749731322491259779840571505450252257752039004138297305219692812627663355385554797626548325174113548040060026034346303460606966743405763173) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d15d994d349351ee
  have hInt18 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (10579742197493946541088834067916502265962885458602519441339455552626726873898135060715824054942472351971352602490512361845374749227935854464096986523 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (10579742197493946541088834067916502265962885458602519441339455552626726873898135060715824054942472351971352602490512361845374749227935854464096986523 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G003082P01AtanSeries.lo) = q11EdgeS001G003082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (10579742197749731322491259779840571505450252257752039004138297305219692812627663355385554797626548325174113548040060026034346303460606966743405763173 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (10579742197749731322491259779840571505450252257752039004138297305219692812627663355385554797626548325174113548040060026034346303460606966743405763173 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G003082P01AtanSeries.hi) = q11EdgeS001G003082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G003082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_22258e1640cb5ad3 : q11EdgeS001G003082P01AtanPositive.lo = N3.frac (8224265835714728679308732850448029458342528461202417549556272702799729785929233336385284118414741742401306787218480311027553281741295586423478052857670395221606639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G003082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a42f9499c239032c : q11EdgeS001G003082P01AtanPositive.hi = N3.frac (8224265835719607386866575435943289848435630101356490336368545686082894805796825872303195255851330781188880655582327998226152440893446860638462246989421177389350673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G003082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P01AtanPositive_exact : atanP q11EdgeS001G003082P01AtanMagnitude = q11EdgeS001G003082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G003082P01AtanMagnitude q11EdgeS001G003082P01AtanReduced q11EdgeS001G003082P01AtanShifted q11EdgeS001G003082P01AtanPositive
    q11EdgeS001G003082P01AtanReduced_exact q11EdgeS001G003082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082P01AtanMagnitude = N3.frac (317314833309186778343) (11942517456250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11942517456250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11942517456249999999 rfl
  have hInt7 : (1 : Int) * 11942517456250000000 < (317314833309186778343 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 305372315852936778342 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G003082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G003082P01AtanShifted.lo = N3.frac (10579742197493946541088834067916502265962885458602519441339455552626726873898135060715824054942472351971352602490512361845374749227935854464096986523) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d3a12816632983a8
  have hBridge24 : q11EdgeS001G003082P01AtanShifted.hi = N3.frac (10579742197749731322491259779840571505450252257752039004138297305219692812627663355385554797626548325174113548040060026034346303460606966743405763173) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d15d994d349351ee
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (10579742197749731322491259779840571505450252257752039004138297305219692812627663355385554797626548325174113548040060026034346303460606966743405763173 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8224265835714728679308732850448029458342528461202417549556272702799729785929233336385284118414741742401306787218480311027553281741295586423478052857670395221606639 : Int) * 100000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G003082P01AtanShifted.hi) = N3.frac (8224265835714728679308732850448029458342528461202417549556272702799729785929233336385284118414741742401306787218480311027553281741295586423478052857670395221606639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (10579742197493946541088834067916502265962885458602519441339455552626726873898135060715824054942472351971352602490512361845374749227935854464096986523 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8224265835719607386866575435943289848435630101356490336368545686082894805796825872303195255851330781188880655582327998226152440893446860638462246989421177389350673 : Int) * 200000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G003082P01AtanShifted.lo) = N3.frac (8224265835719607386866575435943289848435630101356490336368545686082894805796825872303195255851330781188880655582327998226152440893446860638462246989421177389350673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G003082P01AtanPositive.lo = N3.frac (8224265835714728679308732850448029458342528461202417549556272702799729785929233336385284118414741742401306787218480311027553281741295586423478052857670395221606639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_22258e1640cb5ad3
  have hBridge46 : q11EdgeS001G003082P01AtanPositive.hi = N3.frac (8224265835719607386866575435943289848435630101356490336368545686082894805796825872303195255851330781188880655582327998226152440893446860638462246989421177389350673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a42f9499c239032c
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (8224265835714728679308732850448029458342528461202417549556272702799729785929233336385284118414741742401306787218480311027553281741295586423478052857670395221606639 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8224265835714728679308732850448029458342528461202417549556272702799729785929233336385284118414741742401306787218480311027553281741295586423478052857670395221606639 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G003082P01AtanShifted.hi) = q11EdgeS001G003082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (8224265835719607386866575435943289848435630101356490336368545686082894805796825872303195255851330781188880655582327998226152440893446860638462246989421177389350673 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8224265835719607386866575435943289848435630101356490336368545686082894805796825872303195255851330781188880655582327998226152440893446860638462246989421177389350673 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G003082P01AtanShifted.lo) = q11EdgeS001G003082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G003082P01AtanValue_exact : atanI q11EdgeS001G003082P01AtanArgument = q11EdgeS001G003082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G003082P01AtanArgument q11EdgeS001G003082P01AtanMagnitude q11EdgeS001G003082P01AtanPositive q11EdgeS001G003082P01AtanValue
    q11EdgeS001G003082P01AtanMagnitude_exact q11EdgeS001G003082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082P01AtanArgument = N3.frac (317314833309186778343) (11942517456250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11942517456250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11942517456249999999 rfl
  have hInt7 : (0 : Int) * 11942517456250000000 ≤ (317314833309186778343 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 317314833309186778343 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G003082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G003082P01AtanPositive.lo = N3.frac (8224265835714728679308732850448029458342528461202417549556272702799729785929233336385284118414741742401306787218480311027553281741295586423478052857670395221606639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_22258e1640cb5ad3
  have hBridge10 : q11EdgeS001G003082P01AtanPositive.hi = N3.frac (8224265835719607386866575435943289848435630101356490336368545686082894805796825872303195255851330781188880655582327998226152440893446860638462246989421177389350673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a42f9499c239032c
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1685746933247 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (8224265835714728679308732850448029458342528461202417549556272702799729785929233336385284118414741742401306787218480311027553281741295586423478052857670395221606639 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3418907422380632197563648283354560459120114704933754227826860800178298102581854722158315087162652591050782054124043048208899155451763117192215097393967892858404864 rfl
  have hInt13 : (8224265835714728679308732850448029458342528461202417549556272702799729785929233336385284118414741742401306787218480311027553281741295586423478052857670395221606639 : Int) * 1099511627776 < ((1685746933247 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1945287960652504935561048342012916051593294846165779825611353511281238258164007947150125632918485861131774255093934907736133119346574468700341702606032107141595135 rfl
  have hBridge14 : (rdn q11EdgeS001G003082P01AtanPositive.lo) = N3.frac (1685746933247) 1099511627776 := root129_rdn_cert (1685746933247 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1685746933249 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (8224265835719607386866575435943289848435630101356490336368545686082894805796825872303195255851330781188880655582327998226152440893446860638462246989421177389350673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3418907727714069917105150302230012502826678417781114158529054220558810899246213089473540385566059625443546127170703958590602444963233391212547803411404597911093247 rfl
  have hInt17 : (8224265835719607386866575435943289848435630101356490336368545686082894805796825872303195255851330781188880655582327998226152440893446860638462246989421177389350673 : Int) * 1099511627776 ≤ (1685746933249 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1945287655319067216019546323137464007886731133318419894909160090900725461499649579834900334515078826739010182047273997354429829835104194680008996588595402088906752 rfl
  have hBridge18 : (rup q11EdgeS001G003082P01AtanPositive.hi) = N3.frac (1685746933249) 1099511627776 := root129_rup_cert (1685746933249 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G003082P01AtanValue.lo = N3.frac (1685746933247) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G003082P01AtanValue.hi = N3.frac (1685746933249) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1685746933247 : Int) * 1099511627776 = (1685746933247 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G003082P01AtanPositive.lo) = q11EdgeS001G003082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1685746933249 : Int) * 1099511627776 = (1685746933249 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G003082P01AtanPositive.hi) = q11EdgeS001G003082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G003082P01 : EV := ⟨⟨((-522510483729 : Rat) / 1099511627776), ((-261255241863 : Rat) / 549755813888)⟩, ⟨((1556977797109 : Rat) / 2199023255552), ((1556977797111 : Rat) / 2199023255552)⟩, ⟨((1685746933247 : Rat) / 1099511627776), ((1685746933249 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G003082P01AtU_exact : edge q11EdgeS001G003082P01U q11EdgeS001G003082Y = q11EdgeS001G003082P01 := by
  refine q11Edge082_exact q11EdgeS001G003082P01U q11EdgeS001G003082Y q11EdgeS001G003082P01LogArgument q11EdgeS001G003082P01AtanArgument q11EdgeS001G003082P01LogValue q11EdgeS001G003082P01AtanValue q11EdgeS001G003082P01
    q11EdgeS001G003082P01LogArgument_exact q11EdgeS001G003082P01AtanArgument_exact q11EdgeS001G003082P01LogValue_exact q11EdgeS001G003082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082P01U = N3.frac (317314833309186778343) (156424060721274222500) := rfl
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
  have hInt17 : 0 < (156424060721274222500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156424060721274222499 rfl
  have hInt18 : (0 : Int) * 156424060721274222500 ≤ (317314833309186778343 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 317314833309186778343 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G003082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62569624288509689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62569624288509688 rfl
  have hInt22 : (0 : Int) * 62569624288509689 ≤ (4777006982500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4777006982500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G003082P01LogValue.lo = N3.frac (1556977797109) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G003082P01LogValue.hi = N3.frac (1556977797111) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1556977797109 : Int) * (2199023255552 : Int) = (1556977797109 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P01LogValue.lo) = N3.frac (1556977797109) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1556977797111 : Int) * (2199023255552 : Int) = (1556977797111 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P01LogValue.hi) = N3.frac (1556977797111) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G003082P01AtanValue.lo = N3.frac (1685746933247) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G003082P01AtanValue.hi = N3.frac (1685746933249) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1556977797109 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-642045458443 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P01LogValue.lo) - (1 : Rat)) = N3.frac (-642045458443) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (156424060721274222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (343980147253960170027687608320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (317314833309186778343 : Int) * (-642045458443 : Int) * (343980147253960170027687608320000 : Int) = (-203730547622760951864745658899949 : Int) * 156424060721274222500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G003082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P01LogValue.lo) - (1 : Rat))) = N3.frac (-203730547622760951864745658899949) (343980147253960170027687608320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62569624288509689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (165375070795173158667157504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4777006982500000 : Int) * (1685746933247 : Int) * (165375070795173158667157504 : Int) = (19357752093386731723984375 : Int) * 62569624288509689 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G003082Y * q11EdgeS001G003082P01AtanValue.lo) = N3.frac (19357752093386731723984375) (165375070795173158667157504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (343980147253960170027687608320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (165375070795173158667157504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (20234126309056480589863976960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-203730547622760951864745658899949 : Int) * 165375070795173158667157504 + (19357752093386731723984375 : Int) * 343980147253960170027687608320000) * (20234126309056480589863976960000 : Int) = (-9615671956971561757579891699997 : Int) * 343980147253960170027687608320000 * 165375070795173158667157504 := rfl
  have hBridge57 : ((q11EdgeS001G003082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082P01AtanValue.lo)) = N3.frac (-9615671956971561757579891699997) (20234126309056480589863976960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1556977797111 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-642045458441 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P01LogValue.hi) - (1 : Rat)) = N3.frac (-642045458441) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (156424060721274222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (343980147253960170027687608320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (317314833309186778343 : Int) * (-642045458441 : Int) * (343980147253960170027687608320000 : Int) = (-203730547622126322198127285343263 : Int) * 156424060721274222500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G003082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P01LogValue.hi) - (1 : Rat))) = N3.frac (-203730547622126322198127285343263) (343980147253960170027687608320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62569624288509689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2149875920337251062673047552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4777006982500000 : Int) * (1685746933249 : Int) * (2149875920337251062673047552 : Int) = (251650777214326075348203125 : Int) * 62569624288509689 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G003082Y * q11EdgeS001G003082P01AtanValue.hi) = N3.frac (251650777214326075348203125) (2149875920337251062673047552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (343980147253960170027687608320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2149875920337251062673047552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (343980147253960170027687608320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-203730547622126322198127285343263 : Int) * 2149875920337251062673047552 + (251650777214326075348203125 : Int) * 343980147253960170027687608320000) * (343980147253960170027687608320000 : Int) = (-163466423267834150142414785343263 : Int) * 343980147253960170027687608320000 * 2149875920337251062673047552 := rfl
  have hBridge77 : ((q11EdgeS001G003082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082P01AtanValue.hi)) = N3.frac (-163466423267834150142414785343263) (343980147253960170027687608320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (20234126309056480589863976960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-522510483729 : Int) * 20234126309056480589863976960000 ≤ (-9615671956971561757579891699997 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8949727174547626251817559523328 rfl
  have hInt80 : (-9615671956971561757579891699997 : Int) * 1099511627776 < ((-522510483729 : Int)+1) * 20234126309056480589863976960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11284399134508854338046417436671 rfl
  have hBridge81 : (rdn ((q11EdgeS001G003082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082P01AtanValue.lo))) = N3.frac (-522510483729) 1099511627776 := root129_rdn_cert (-522510483729 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (343980147253960170027687608320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-522510483726 : Int)-1) * 343980147253960170027687608320000 < (-163466423267834150142414785343263 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 214491512470156354386181763366911 rfl
  have hInt84 : (-163466423267834150142414785343263 : Int) * 1099511627776 ≤ (-522510483726 : Int) * 343980147253960170027687608320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129488634783803815641505844953088 rfl
  have hBridge85 : (rup ((q11EdgeS001G003082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082P01AtanValue.hi))) = N3.frac (-522510483726) 1099511627776 := root129_rup_cert (-522510483726 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G003082P01.g.lo = N3.frac (-522510483729) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-522510483729 : Int) * 1099511627776 = (-522510483729 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G003082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082P01AtanValue.lo))) = q11EdgeS001G003082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G003082P01.g.hi = N3.frac (-261255241863) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-522510483726 : Int) * 549755813888 = (-261255241863 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G003082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082P01AtanValue.hi))) = q11EdgeS001G003082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G003082P01.l.lo = N3.frac (1556977797109) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1556977797109 : Int) * 2199023255552 = (1556977797109 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P01LogValue.lo) = q11EdgeS001G003082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G003082P01.l.hi = N3.frac (1556977797111) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1556977797111 : Int) * 2199023255552 = (1556977797111 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P01LogValue.hi) = q11EdgeS001G003082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G003082P01.a.lo = N3.frac (1685746933247) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1685746933247 : Int) * 1099511627776 = (1685746933247 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G003082P01AtanValue.lo = q11EdgeS001G003082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G003082P01.a.hi = N3.frac (1685746933249) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1685746933249 : Int) * 1099511627776 = (1685746933249 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G003082P01AtanValue.hi = q11EdgeS001G003082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G003082P01_exact : edge (q11EdgeS001G003082X - pinnedEdge 1) q11EdgeS001G003082Y = q11EdgeS001G003082P01 := by
  rw [q11EdgeS001G003082P01U_exact]
  exact q11EdgeS001G003082P01AtU_exact

end Li2Lean.P0.Q11Data
end
