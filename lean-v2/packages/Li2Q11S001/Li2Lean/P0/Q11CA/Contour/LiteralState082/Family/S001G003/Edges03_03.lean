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
def q11EdgeS001G003082P03U : Rat := ((139104409064434111359 : Rat) / 78212030360637111250)
def q11EdgeS001G003082P03LogArgument : Rat := ((19385692551963627956885533993624012826881 : Rat) / 6117121693133221258455801010744876562500)
def q11EdgeS001G003082P03AtanArgument : Rat := ((139104409064434111359 : Rat) / 5971258728125000000)
theorem q11EdgeS001G003082P03U_exact : q11EdgeS001G003082X - pinnedEdge 3 = q11EdgeS001G003082P03U := by
  have hBridge1 : q11EdgeS001G003082X = N3.frac (751947712159329223561) (312848121442548445000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78212030360637111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751947712159329223561 : Int) * 32 - (20 : Int) * 312848121442548445000) * (78212030360637111250 : Int) = (139104409064434111359 : Int) * 312848121442548445000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G003082X - pinnedEdge 3) = N3.frac (139104409064434111359) (78212030360637111250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G003082P03U = N3.frac (139104409064434111359) (78212030360637111250) := rfl
  have hInt9 : (78212030360637111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78212030360637111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (139104409064434111359 : Int) * 78212030360637111250 = (139104409064434111359 : Int) * 78212030360637111250 := rfl
  have hBridge12 : (q11EdgeS001G003082X - pinnedEdge 3) = q11EdgeS001G003082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G003082P03LogArgument_exact : q11EdgeS001G003082P03U ^ 2 + q11EdgeS001G003082Y ^ 2 = q11EdgeS001G003082P03LogArgument := by
  have hBridge1 : q11EdgeS001G003082P03U = N3.frac (139104409064434111359) (78212030360637111250) := rfl
  have hInt2 : (78212030360637111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78212030360637111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6117121693133221258455801010744876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (139104409064434111359 : Int) * (139104409064434111359 : Int) * (6117121693133221258455801010744876562500 : Int) = (19350036621165418964219518368624012826881 : Int) * 78212030360637111250 * 78212030360637111250 := rfl
  have hBridge6 : (q11EdgeS001G003082P03U * q11EdgeS001G003082P03U) = N3.frac (19350036621165418964219518368624012826881) (6117121693133221258455801010744876562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P03U ^ 2) = (q11EdgeS001G003082P03U * q11EdgeS001G003082P03U) := pow_two q11EdgeS001G003082P03U
  have hBridge8 : (q11EdgeS001G003082P03U ^ 2) = N3.frac (19350036621165418964219518368624012826881) (6117121693133221258455801010744876562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082Y = N3.frac (4777006982500000) (62569624288509689) := rfl
  have hInt10 : (62569624288509689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62569624288509689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3914957883605261605411712646876721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4777006982500000 : Int) * (4777006982500000 : Int) * (3914957883605261605411712646876721 : Int) = (22819795710853755306250000000000 : Int) * 62569624288509689 * 62569624288509689 := rfl
  have hBridge14 : (q11EdgeS001G003082Y * q11EdgeS001G003082Y) = N3.frac (22819795710853755306250000000000) (3914957883605261605411712646876721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G003082Y ^ 2) = (q11EdgeS001G003082Y * q11EdgeS001G003082Y) := pow_two q11EdgeS001G003082Y
  have hBridge16 : (q11EdgeS001G003082Y ^ 2) = N3.frac (22819795710853755306250000000000) (3914957883605261605411712646876721) := hBridge15.trans hBridge14
  have hInt17 : (6117121693133221258455801010744876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3914957883605261605411712646876721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6117121693133221258455801010744876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((19350036621165418964219518368624012826881 : Int) * 3914957883605261605411712646876721 + (22819795710853755306250000000000 : Int) * 6117121693133221258455801010744876562500) * (6117121693133221258455801010744876562500 : Int) = (19385692551963627956885533993624012826881 : Int) * 6117121693133221258455801010744876562500 * 3914957883605261605411712646876721 := rfl
  have hBridge21 : ((q11EdgeS001G003082P03U ^ 2) + (q11EdgeS001G003082Y ^ 2)) = N3.frac (19385692551963627956885533993624012826881) (6117121693133221258455801010744876562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G003082P03LogArgument = N3.frac (19385692551963627956885533993624012826881) (6117121693133221258455801010744876562500) := rfl
  have hInt23 : (6117121693133221258455801010744876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6117121693133221258455801010744876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19385692551963627956885533993624012826881 : Int) * 6117121693133221258455801010744876562500 = (19385692551963627956885533993624012826881 : Int) * 6117121693133221258455801010744876562500 := rfl
  have hBridge26 : ((q11EdgeS001G003082P03U ^ 2) + (q11EdgeS001G003082Y ^ 2)) = q11EdgeS001G003082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G003082P03AtanArgument_exact : q11EdgeS001G003082P03U / q11EdgeS001G003082Y = q11EdgeS001G003082P03AtanArgument := by
  have hBridge1 : q11EdgeS001G003082P03U = N3.frac (139104409064434111359) (78212030360637111250) := rfl
  have hBridge2 : q11EdgeS001G003082Y = N3.frac (4777006982500000) (62569624288509689) := rfl
  have hInt3 : (78212030360637111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62569624288509689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5971258728125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4777006982500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (139104409064434111359 : Int) * 62569624288509689 * (5971258728125000000 : Int) = (139104409064434111359 : Int) * 78212030360637111250 * (4777006982500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G003082P03U / q11EdgeS001G003082Y) = N3.frac (139104409064434111359) (5971258728125000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G003082P03AtanArgument = N3.frac (139104409064434111359) (5971258728125000000) := rfl
  have hInt10 : (5971258728125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5971258728125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (139104409064434111359 : Int) * 5971258728125000000 = (139104409064434111359 : Int) * 5971258728125000000 := rfl
  have hBridge13 : (q11EdgeS001G003082P03U / q11EdgeS001G003082Y) = q11EdgeS001G003082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G003082P03LogK : Int := 2
def q11EdgeS001G003082P03LogDown : Rat := ((435556039315 : Rat) / 549755813888)
def q11EdgeS001G003082P03LogUp : Rat := ((871112078631 : Rat) / 1099511627776)
def q11EdgeS001G003082P03LogY : Rat := ((-114199774573 : Rat) / 985311853203)
theorem q11EdgeS001G003082P03LogK_exact : logRed q11EdgeS001G003082P03LogArgument = q11EdgeS001G003082P03LogK := by
  have hBridge1 : q11EdgeS001G003082P03LogArgument = N3.frac (19385692551963627956885533993624012826881) (6117121693133221258455801010744876562500) := rfl
  have hInt2 : (6117121693133221258455801010744876562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1347137097672967098853774059776774216979 : Int) * 19385692551963627956885533993624012826881 + (4269195041541899427333416668782316947637 : Int) * 6117121693133221258455801010744876562500 = 1 := rfl
  have hBridge4 : q11EdgeS001G003082P03LogArgument.num = (19385692551963627956885533993624012826881 : Int) ∧ q11EdgeS001G003082P03LogArgument.den = (6117121693133221258455801010744876562500 : Nat) := N3.canonical hInt2 (-1347137097672967098853774059776774216979) (4269195041541899427333416668782316947637) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 19385692551963627956885533993624012826881 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (19385692551963627956885533993624012826881 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 19385692551963627956885533993624012826881 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6117121693133221258455801010744876562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6117121693133221258455801010744876562500 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6117121693133221258455801010744876562500 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6117121693133221258455801010744876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12234243386266442516911602021489753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19385692551963627956885533993624012826881 : Int) * 1 * (12234243386266442516911602021489753125000 : Int) = (19385692551963627956885533993624012826881 : Int) * 6117121693133221258455801010744876562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G003082P03LogArgument / pow2z (1 : Int)) = N3.frac (19385692551963627956885533993624012826881) (12234243386266442516911602021489753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (12234243386266442516911602021489753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12234243386266442516911602021489753124999 rfl
  have hInt41 : (4 : Int) * 12234243386266442516911602021489753125000 < (19385692551963627956885533993624012826881 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9220104110825113803010193894913025980642 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G003082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (133 : Int) - 132 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G003082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G003082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 19385692551963627956885533993624012826881 : Int) - (Nat.log2 6117121693133221258455801010744876562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G003082P03LogArgument (1) he hBridge42
theorem q11EdgeS001G003082P03LogDown_exact : rdn (q11EdgeS001G003082P03LogArgument / pow2z q11EdgeS001G003082P03LogK) = q11EdgeS001G003082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G003082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G003082P03LogK]
  have hBridge8 : pow2z q11EdgeS001G003082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P03LogArgument = N3.frac (19385692551963627956885533993624012826881) (6117121693133221258455801010744876562500) := rfl
  have hInt10 : (6117121693133221258455801010744876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24468486772532885033823204042979506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19385692551963627956885533993624012826881 : Int) * 1 * (24468486772532885033823204042979506250000 : Int) = (19385692551963627956885533993624012826881 : Int) * 6117121693133221258455801010744876562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082P03LogArgument / pow2z q11EdgeS001G003082P03LogK) = N3.frac (19385692551963627956885533993624012826881) (24468486772532885033823204042979506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24468486772532885033823204042979506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (871112078630 : Int) * 24468486772532885033823204042979506250000 ≤ (19385692551963627956885533993624012826881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22826568177125498830022800676455161546656 rfl
  have hInt18 : (19385692551963627956885533993624012826881 : Int) * 1099511627776 < ((871112078630 : Int)+1) * 24468486772532885033823204042979506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1641918595407386203800403366524344703343 rfl
  have hBridge19 : (rdn (q11EdgeS001G003082P03LogArgument / pow2z q11EdgeS001G003082P03LogK)) = N3.frac (871112078630) 1099511627776 := root129_rdn_cert (871112078630 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G003082P03LogDown = N3.frac (435556039315) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (871112078630 : Int) * 549755813888 = (435556039315 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G003082P03LogArgument / pow2z q11EdgeS001G003082P03LogK)) = q11EdgeS001G003082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G003082P03LogUp_exact : rup (q11EdgeS001G003082P03LogArgument / pow2z q11EdgeS001G003082P03LogK) = q11EdgeS001G003082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G003082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G003082P03LogK]
  have hBridge8 : pow2z q11EdgeS001G003082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P03LogArgument = N3.frac (19385692551963627956885533993624012826881) (6117121693133221258455801010744876562500) := rfl
  have hInt10 : (6117121693133221258455801010744876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24468486772532885033823204042979506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19385692551963627956885533993624012826881 : Int) * 1 * (24468486772532885033823204042979506250000 : Int) = (19385692551963627956885533993624012826881 : Int) * 6117121693133221258455801010744876562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082P03LogArgument / pow2z q11EdgeS001G003082P03LogK) = N3.frac (19385692551963627956885533993624012826881) (24468486772532885033823204042979506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24468486772532885033823204042979506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((871112078631 : Int)-1) * 24468486772532885033823204042979506250000 < (19385692551963627956885533993624012826881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22826568177125498830022800676455161546655 rfl
  have hInt18 : (19385692551963627956885533993624012826881 : Int) * 1099511627776 ≤ (871112078631 : Int) * 24468486772532885033823204042979506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1641918595407386203800403366524344703344 rfl
  have hBridge19 : (rup (q11EdgeS001G003082P03LogArgument / pow2z q11EdgeS001G003082P03LogK)) = N3.frac (871112078631) 1099511627776 := root129_rup_cert (871112078631 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G003082P03LogUp = N3.frac (871112078631) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (871112078631 : Int) * 1099511627776 = (871112078631 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G003082P03LogArgument / pow2z q11EdgeS001G003082P03LogK)) = q11EdgeS001G003082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G003082P03LogY_exact : logCoordinate q11EdgeS001G003082P03LogDown = q11EdgeS001G003082P03LogY := by
  have hBridge1 : q11EdgeS001G003082P03LogDown = N3.frac (435556039315) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((435556039315 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-114199774573 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G003082P03LogDown - (1 : Rat)) = N3.frac (-114199774573) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((435556039315 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (985311853203 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G003082P03LogDown + (1 : Rat)) = N3.frac (985311853203) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (985311853203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (985311853203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-114199774573 : Int) * 549755813888 * (985311853203 : Int) = (-114199774573 : Int) * 549755813888 * (985311853203 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G003082P03LogDown - (1 : Rat)) / (q11EdgeS001G003082P03LogDown + (1 : Rat))) = N3.frac (-114199774573) (985311853203) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G003082P03LogDown = ((q11EdgeS001G003082P03LogDown - (1 : Rat)) / (q11EdgeS001G003082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G003082P03LogDown = N3.frac (-114199774573) (985311853203) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G003082P03LogY = N3.frac (-114199774573) (985311853203) := rfl
  have hInt23 : (985311853203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (985311853203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-114199774573 : Int) * 985311853203 = (-114199774573 : Int) * 985311853203 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G003082P03LogDown = q11EdgeS001G003082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G003082P03LogH0 : Rat := ((37060508909360537131480491363355641485559733233498048908321601709018309935867510988308935593967504156860230652480118224652 : Rat) / 36893961775550433463024363681459290784210288072010794339362110188511118788745342962819752704069172392129212159682085865985)
def q11EdgeS001G003082P03LogH1 : Rat := ((12770463785923483067982259963313787838882313677554801913474132446603327362898422956102371451011923 : Rat) / 38002124706805025312412872860538394643108395928674187632326229952750778485541406066553094132488665)
def q11EdgeS001G003082P03LogH2 : Rat := ((7904626308071568144486148815972108810835923542656289892153083517859728992 : Rat) / 39143572897302786308837397189412052873253653786438525829464912834808115185)
def q11EdgeS001G003082P03LogH3 : Rat := ((1164148501359505441787447828544663580050187576879 : Rat) / 8063861223486187601533928860299144836181611237493)
def q11EdgeS001G003082P03LogH4 : Rat := ((133291459571584550505460 : Rat) / 1186581547631736937216811)
def q11EdgeS001G003082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G003082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G003082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G003082P03LogP1 : Rat := ((13041588512524017332329 : Rat) / 970839448062330221359209)
def q11EdgeS001G003082P03LogP2 : Rat := ((170083030929998410987056139373477201628564241 : Rat) / 942529233913969979400069607047951993839409105681)
def q11EdgeS001G003082P03LogP3 : Rat := ((2218152902351934409049414491217857272156442241093699679895222647289 : Rat) / 915044561235649550076718375856385651582552945657004499909569390943566329)
def q11EdgeS001G003082P03LogP4 : Rat := ((28928237410334796136624642367935989548238490964362019853229103806154226149831887063906081 : Rat) / 888361356782455137173287936999598835812923541189786204392041739155213003558110791166176226473761)
def q11EdgeS001G003082P03LogP5 : Rat := ((377270168698189805166009537568060578951708660525938279423210162555291681748861886983703233927589540908220992649 : Rat) / 862456249298581561473296813332814589760759980904148439101971407004156023633008017312669543731487146828994569966594215049)
def q11EdgeS001G003082P03LogP6 : Rat := ((4920202298212310265617085458464447845439258680742526202551991685435799343692863647393829090156361653500154660468442628681125299049521 : Rat) / 837306549046942399255127275563638616698574226873753514238903720494327343685374498117489036949748537498175511356120153457278543476456037222536241)
theorem q11EdgeS001G003082P03LogH6_exact : hsum (q11EdgeS001G003082P03LogY ^ 2) 6 0 = q11EdgeS001G003082P03LogH6 := by
  have hBridge1 : q11EdgeS001G003082P03LogY = N3.frac (-114199774573) (985311853203) := rfl
  have hInt2 : (985311853203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985311853203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (970839448062330221359209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114199774573 : Int) * (-114199774573 : Int) * (970839448062330221359209 : Int) = (13041588512524017332329 : Int) * 985311853203 * 985311853203 := rfl
  have hBridge6 : (q11EdgeS001G003082P03LogY * q11EdgeS001G003082P03LogY) = N3.frac (13041588512524017332329) (970839448062330221359209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P03LogY ^ 2) = (q11EdgeS001G003082P03LogY * q11EdgeS001G003082P03LogY) := pow_two q11EdgeS001G003082P03LogY
  have hBridge8 : (q11EdgeS001G003082P03LogY ^ 2) = N3.frac (13041588512524017332329) (970839448062330221359209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G003082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G003082P03LogH5_exact : hsum (q11EdgeS001G003082P03LogY ^ 2) 5 1 = q11EdgeS001G003082P03LogH5 := by
  have hBridge1 : q11EdgeS001G003082P03LogY = N3.frac (-114199774573) (985311853203) := rfl
  have hInt2 : (985311853203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985311853203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (970839448062330221359209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114199774573 : Int) * (-114199774573 : Int) * (970839448062330221359209 : Int) = (13041588512524017332329 : Int) * 985311853203 * 985311853203 := rfl
  have hBridge6 : (q11EdgeS001G003082P03LogY * q11EdgeS001G003082P03LogY) = N3.frac (13041588512524017332329) (970839448062330221359209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P03LogY ^ 2) = (q11EdgeS001G003082P03LogY * q11EdgeS001G003082P03LogY) := pow_two q11EdgeS001G003082P03LogY
  have hBridge8 : (q11EdgeS001G003082P03LogY ^ 2) = N3.frac (13041588512524017332329) (970839448062330221359209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (970839448062330221359209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13041588512524017332329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 970839448062330221359209 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G003082P03LogY ^ 2) * q11EdgeS001G003082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G003082P03LogY ^ 2) * q11EdgeS001G003082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G003082P03LogY ^ 2) * q11EdgeS001G003082P03LogH6)) = q11EdgeS001G003082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082P03LogY ^ 2) 5 0 q11EdgeS001G003082P03LogH6 q11EdgeS001G003082P03LogH5 q11EdgeS001G003082P03LogH6_exact hBridge32
theorem q11EdgeS001G003082P03LogH4_exact : hsum (q11EdgeS001G003082P03LogY ^ 2) 4 2 = q11EdgeS001G003082P03LogH4 := by
  have hBridge1 : q11EdgeS001G003082P03LogY = N3.frac (-114199774573) (985311853203) := rfl
  have hInt2 : (985311853203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985311853203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (970839448062330221359209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114199774573 : Int) * (-114199774573 : Int) * (970839448062330221359209 : Int) = (13041588512524017332329 : Int) * 985311853203 * 985311853203 := rfl
  have hBridge6 : (q11EdgeS001G003082P03LogY * q11EdgeS001G003082P03LogY) = N3.frac (13041588512524017332329) (970839448062330221359209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P03LogY ^ 2) = (q11EdgeS001G003082P03LogY * q11EdgeS001G003082P03LogY) := pow_two q11EdgeS001G003082P03LogY
  have hBridge8 : (q11EdgeS001G003082P03LogY ^ 2) = N3.frac (13041588512524017332329) (970839448062330221359209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P03LogH4 = N3.frac (133291459571584550505460) (1186581547631736937216811) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (970839448062330221359209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10679233928685632434951299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13041588512524017332329 : Int) * (1 : Int) * (10679233928685632434951299 : Int) = (13041588512524017332329 : Int) * 970839448062330221359209 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G003082P03LogY ^ 2) * q11EdgeS001G003082P03LogH5) = N3.frac (13041588512524017332329) (10679233928685632434951299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10679233928685632434951299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1186581547631736937216811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10679233928685632434951299 + (13041588512524017332329 : Int) * 9) * (1186581547631736937216811 : Int) = (133291459571584550505460 : Int) * 9 * 10679233928685632434951299 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G003082P03LogY ^ 2) * q11EdgeS001G003082P03LogH5)) = N3.frac (133291459571584550505460) (1186581547631736937216811) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1186581547631736937216811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1186581547631736937216811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (133291459571584550505460 : Int) * 1186581547631736937216811 = (133291459571584550505460 : Int) * 1186581547631736937216811 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G003082P03LogY ^ 2) * q11EdgeS001G003082P03LogH5)) = q11EdgeS001G003082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082P03LogY ^ 2) 4 1 q11EdgeS001G003082P03LogH5 q11EdgeS001G003082P03LogH4 q11EdgeS001G003082P03LogH5_exact hBridge32
theorem q11EdgeS001G003082P03LogH3_exact : hsum (q11EdgeS001G003082P03LogY ^ 2) 3 3 = q11EdgeS001G003082P03LogH3 := by
  have hBridge1 : q11EdgeS001G003082P03LogY = N3.frac (-114199774573) (985311853203) := rfl
  have hInt2 : (985311853203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985311853203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (970839448062330221359209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114199774573 : Int) * (-114199774573 : Int) * (970839448062330221359209 : Int) = (13041588512524017332329 : Int) * 985311853203 * 985311853203 := rfl
  have hBridge6 : (q11EdgeS001G003082P03LogY * q11EdgeS001G003082P03LogY) = N3.frac (13041588512524017332329) (970839448062330221359209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P03LogY ^ 2) = (q11EdgeS001G003082P03LogY * q11EdgeS001G003082P03LogY) := pow_two q11EdgeS001G003082P03LogY
  have hBridge8 : (q11EdgeS001G003082P03LogY ^ 2) = N3.frac (13041588512524017332329) (970839448062330221359209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P03LogH3 = N3.frac (1164148501359505441787447828544663580050187576879) (8063861223486187601533928860299144836181611237493) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082P03LogH4 = N3.frac (133291459571584550505460) (1186581547631736937216811) := rfl
  have hInt19 : (970839448062330221359209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1186581547631736937216811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1151980174783741085933418408614163548025944462499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13041588512524017332329 : Int) * (133291459571584550505460 : Int) * (1151980174783741085933418408614163548025944462499 : Int) = (1738332367966336550575631418642861717749016340 : Int) * 970839448062330221359209 * 1186581547631736937216811 := rfl
  have hBridge23 : ((q11EdgeS001G003082P03LogY ^ 2) * q11EdgeS001G003082P03LogH4) = N3.frac (1738332367966336550575631418642861717749016340) (1151980174783741085933418408614163548025944462499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1151980174783741085933418408614163548025944462499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8063861223486187601533928860299144836181611237493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1151980174783741085933418408614163548025944462499 + (1738332367966336550575631418642861717749016340 : Int) * 7) * (8063861223486187601533928860299144836181611237493 : Int) = (1164148501359505441787447828544663580050187576879 : Int) * 7 * 1151980174783741085933418408614163548025944462499 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G003082P03LogY ^ 2) * q11EdgeS001G003082P03LogH4)) = N3.frac (1164148501359505441787447828544663580050187576879) (8063861223486187601533928860299144836181611237493) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8063861223486187601533928860299144836181611237493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8063861223486187601533928860299144836181611237493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1164148501359505441787447828544663580050187576879 : Int) * 8063861223486187601533928860299144836181611237493 = (1164148501359505441787447828544663580050187576879 : Int) * 8063861223486187601533928860299144836181611237493 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G003082P03LogY ^ 2) * q11EdgeS001G003082P03LogH4)) = q11EdgeS001G003082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082P03LogY ^ 2) 3 2 q11EdgeS001G003082P03LogH4 q11EdgeS001G003082P03LogH3 q11EdgeS001G003082P03LogH4_exact hBridge32
theorem q11EdgeS001G003082P03LogH2_exact : hsum (q11EdgeS001G003082P03LogY ^ 2) 2 4 = q11EdgeS001G003082P03LogH2 := by
  have hBridge1 : q11EdgeS001G003082P03LogY = N3.frac (-114199774573) (985311853203) := rfl
  have hInt2 : (985311853203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985311853203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (970839448062330221359209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114199774573 : Int) * (-114199774573 : Int) * (970839448062330221359209 : Int) = (13041588512524017332329 : Int) * 985311853203 * 985311853203 := rfl
  have hBridge6 : (q11EdgeS001G003082P03LogY * q11EdgeS001G003082P03LogY) = N3.frac (13041588512524017332329) (970839448062330221359209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P03LogY ^ 2) = (q11EdgeS001G003082P03LogY * q11EdgeS001G003082P03LogY) := pow_two q11EdgeS001G003082P03LogY
  have hBridge8 : (q11EdgeS001G003082P03LogY ^ 2) = N3.frac (13041588512524017332329) (970839448062330221359209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P03LogH2 = N3.frac (7904626308071568144486148815972108810835923542656289892153083517859728992) (39143572897302786308837397189412052873253653786438525829464912834808115185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082P03LogH3 = N3.frac (1164148501359505441787447828544663580050187576879) (8063861223486187601533928860299144836181611237493) := rfl
  have hInt19 : (970839448062330221359209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8063861223486187601533928860299144836181611237493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7828714579460557261767479437882410574650730757287705165892982566961623037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13041588512524017332329 : Int) * (1164148501359505441787447828544663580050187576879 : Int) * (7828714579460557261767479437882410574650730757287705165892982566961623037 : Int) = (15182345722202176543733875617939647237038557073716945252020190179621191 : Int) * 970839448062330221359209 * 8063861223486187601533928860299144836181611237493 := rfl
  have hBridge23 : ((q11EdgeS001G003082P03LogY ^ 2) * q11EdgeS001G003082P03LogH3) = N3.frac (15182345722202176543733875617939647237038557073716945252020190179621191) (7828714579460557261767479437882410574650730757287705165892982566961623037) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7828714579460557261767479437882410574650730757287705165892982566961623037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (39143572897302786308837397189412052873253653786438525829464912834808115185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7828714579460557261767479437882410574650730757287705165892982566961623037 + (15182345722202176543733875617939647237038557073716945252020190179621191 : Int) * 5) * (39143572897302786308837397189412052873253653786438525829464912834808115185 : Int) = (7904626308071568144486148815972108810835923542656289892153083517859728992 : Int) * 5 * 7828714579460557261767479437882410574650730757287705165892982566961623037 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G003082P03LogY ^ 2) * q11EdgeS001G003082P03LogH3)) = N3.frac (7904626308071568144486148815972108810835923542656289892153083517859728992) (39143572897302786308837397189412052873253653786438525829464912834808115185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (39143572897302786308837397189412052873253653786438525829464912834808115185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39143572897302786308837397189412052873253653786438525829464912834808115185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7904626308071568144486148815972108810835923542656289892153083517859728992 : Int) * 39143572897302786308837397189412052873253653786438525829464912834808115185 = (7904626308071568144486148815972108810835923542656289892153083517859728992 : Int) * 39143572897302786308837397189412052873253653786438525829464912834808115185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G003082P03LogY ^ 2) * q11EdgeS001G003082P03LogH3)) = q11EdgeS001G003082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082P03LogY ^ 2) 2 3 q11EdgeS001G003082P03LogH3 q11EdgeS001G003082P03LogH2 q11EdgeS001G003082P03LogH3_exact hBridge32
theorem q11EdgeS001G003082P03LogH1_exact : hsum (q11EdgeS001G003082P03LogY ^ 2) 1 5 = q11EdgeS001G003082P03LogH1 := by
  have hBridge1 : q11EdgeS001G003082P03LogY = N3.frac (-114199774573) (985311853203) := rfl
  have hInt2 : (985311853203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985311853203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (970839448062330221359209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114199774573 : Int) * (-114199774573 : Int) * (970839448062330221359209 : Int) = (13041588512524017332329 : Int) * 985311853203 * 985311853203 := rfl
  have hBridge6 : (q11EdgeS001G003082P03LogY * q11EdgeS001G003082P03LogY) = N3.frac (13041588512524017332329) (970839448062330221359209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P03LogY ^ 2) = (q11EdgeS001G003082P03LogY * q11EdgeS001G003082P03LogY) := pow_two q11EdgeS001G003082P03LogY
  have hBridge8 : (q11EdgeS001G003082P03LogY ^ 2) = N3.frac (13041588512524017332329) (970839448062330221359209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P03LogH1 = N3.frac (12770463785923483067982259963313787838882313677554801913474132446603327362898422956102371451011923) (38002124706805025312412872860538394643108395928674187632326229952750778485541406066553094132488665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082P03LogH2 = N3.frac (7904626308071568144486148815972108810835923542656289892153083517859728992) (39143572897302786308837397189412052873253653786438525829464912834808115185) := rfl
  have hInt19 : (970839448062330221359209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (39143572897302786308837397189412052873253653786438525829464912834808115185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38002124706805025312412872860538394643108395928674187632326229952750778485541406066553094132488665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13041588512524017332329 : Int) * (7904626308071568144486148815972108810835923542656289892153083517859728992 : Int) * (38002124706805025312412872860538394643108395928674187632326229952750778485541406066553094132488665 : Int) = (103088883655141297177969009800989624512848367996739369365389129019734534384620933918006740182368 : Int) * 970839448062330221359209 * 39143572897302786308837397189412052873253653786438525829464912834808115185 := rfl
  have hBridge23 : ((q11EdgeS001G003082P03LogY ^ 2) * q11EdgeS001G003082P03LogH2) = N3.frac (103088883655141297177969009800989624512848367996739369365389129019734534384620933918006740182368) (38002124706805025312412872860538394643108395928674187632326229952750778485541406066553094132488665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38002124706805025312412872860538394643108395928674187632326229952750778485541406066553094132488665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (38002124706805025312412872860538394643108395928674187632326229952750778485541406066553094132488665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38002124706805025312412872860538394643108395928674187632326229952750778485541406066553094132488665 + (103088883655141297177969009800989624512848367996739369365389129019734534384620933918006740182368 : Int) * 3) * (38002124706805025312412872860538394643108395928674187632326229952750778485541406066553094132488665 : Int) = (12770463785923483067982259963313787838882313677554801913474132446603327362898422956102371451011923 : Int) * 3 * 38002124706805025312412872860538394643108395928674187632326229952750778485541406066553094132488665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G003082P03LogY ^ 2) * q11EdgeS001G003082P03LogH2)) = N3.frac (12770463785923483067982259963313787838882313677554801913474132446603327362898422956102371451011923) (38002124706805025312412872860538394643108395928674187632326229952750778485541406066553094132488665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (38002124706805025312412872860538394643108395928674187632326229952750778485541406066553094132488665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (38002124706805025312412872860538394643108395928674187632326229952750778485541406066553094132488665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12770463785923483067982259963313787838882313677554801913474132446603327362898422956102371451011923 : Int) * 38002124706805025312412872860538394643108395928674187632326229952750778485541406066553094132488665 = (12770463785923483067982259963313787838882313677554801913474132446603327362898422956102371451011923 : Int) * 38002124706805025312412872860538394643108395928674187632326229952750778485541406066553094132488665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G003082P03LogY ^ 2) * q11EdgeS001G003082P03LogH2)) = q11EdgeS001G003082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082P03LogY ^ 2) 1 4 q11EdgeS001G003082P03LogH2 q11EdgeS001G003082P03LogH1 q11EdgeS001G003082P03LogH2_exact hBridge32
theorem q11EdgeS001G003082P03LogH0_exact : hsum (q11EdgeS001G003082P03LogY ^ 2) 0 6 = q11EdgeS001G003082P03LogH0 := by
  have hBridge1 : q11EdgeS001G003082P03LogY = N3.frac (-114199774573) (985311853203) := rfl
  have hInt2 : (985311853203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985311853203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (970839448062330221359209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114199774573 : Int) * (-114199774573 : Int) * (970839448062330221359209 : Int) = (13041588512524017332329 : Int) * 985311853203 * 985311853203 := rfl
  have hBridge6 : (q11EdgeS001G003082P03LogY * q11EdgeS001G003082P03LogY) = N3.frac (13041588512524017332329) (970839448062330221359209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P03LogY ^ 2) = (q11EdgeS001G003082P03LogY * q11EdgeS001G003082P03LogY) := pow_two q11EdgeS001G003082P03LogY
  have hBridge8 : (q11EdgeS001G003082P03LogY ^ 2) = N3.frac (13041588512524017332329) (970839448062330221359209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P03LogH0 = N3.frac (37060508909360537131480491363355641485559733233498048908321601709018309935867510988308935593967504156860230652480118224652) (36893961775550433463024363681459290784210288072010794339362110188511118788745342962819752704069172392129212159682085865985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082P03LogH1 = N3.frac (12770463785923483067982259963313787838882313677554801913474132446603327362898422956102371451011923) (38002124706805025312412872860538394643108395928674187632326229952750778485541406066553094132488665) := rfl
  have hInt19 : (970839448062330221359209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (38002124706805025312412872860538394643108395928674187632326229952750778485541406066553094132488665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36893961775550433463024363681459290784210288072010794339362110188511118788745342962819752704069172392129212159682085865985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13041588512524017332329 : Int) * (12770463785923483067982259963313787838882313677554801913474132446603327362898422956102371451011923 : Int) * (36893961775550433463024363681459290784210288072010794339362110188511118788745342962819752704069172392129212159682085865985 : Int) = (166547133810103668456127681896350701349445161487254568959491520507191147122168025489182889898331764731018492798032358667 : Int) * 970839448062330221359209 * 38002124706805025312412872860538394643108395928674187632326229952750778485541406066553094132488665 := rfl
  have hBridge23 : ((q11EdgeS001G003082P03LogY ^ 2) * q11EdgeS001G003082P03LogH1) = N3.frac (166547133810103668456127681896350701349445161487254568959491520507191147122168025489182889898331764731018492798032358667) (36893961775550433463024363681459290784210288072010794339362110188511118788745342962819752704069172392129212159682085865985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36893961775550433463024363681459290784210288072010794339362110188511118788745342962819752704069172392129212159682085865985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (36893961775550433463024363681459290784210288072010794339362110188511118788745342962819752704069172392129212159682085865985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36893961775550433463024363681459290784210288072010794339362110188511118788745342962819752704069172392129212159682085865985 + (166547133810103668456127681896350701349445161487254568959491520507191147122168025489182889898331764731018492798032358667 : Int) * 1) * (36893961775550433463024363681459290784210288072010794339362110188511118788745342962819752704069172392129212159682085865985 : Int) = (37060508909360537131480491363355641485559733233498048908321601709018309935867510988308935593967504156860230652480118224652 : Int) * 1 * 36893961775550433463024363681459290784210288072010794339362110188511118788745342962819752704069172392129212159682085865985 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G003082P03LogY ^ 2) * q11EdgeS001G003082P03LogH1)) = N3.frac (37060508909360537131480491363355641485559733233498048908321601709018309935867510988308935593967504156860230652480118224652) (36893961775550433463024363681459290784210288072010794339362110188511118788745342962819752704069172392129212159682085865985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (36893961775550433463024363681459290784210288072010794339362110188511118788745342962819752704069172392129212159682085865985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36893961775550433463024363681459290784210288072010794339362110188511118788745342962819752704069172392129212159682085865985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37060508909360537131480491363355641485559733233498048908321601709018309935867510988308935593967504156860230652480118224652 : Int) * 36893961775550433463024363681459290784210288072010794339362110188511118788745342962819752704069172392129212159682085865985 = (37060508909360537131480491363355641485559733233498048908321601709018309935867510988308935593967504156860230652480118224652 : Int) * 36893961775550433463024363681459290784210288072010794339362110188511118788745342962819752704069172392129212159682085865985 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G003082P03LogY ^ 2) * q11EdgeS001G003082P03LogH1)) = q11EdgeS001G003082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082P03LogY ^ 2) 0 5 q11EdgeS001G003082P03LogH1 q11EdgeS001G003082P03LogH0 q11EdgeS001G003082P03LogH1_exact hBridge32
theorem q11EdgeS001G003082P03LogP0_exact : (q11EdgeS001G003082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G003082P03LogP0 := by
  have hBridge1 : q11EdgeS001G003082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G003082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G003082P03LogP1_exact : (q11EdgeS001G003082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G003082P03LogP1 := by
  have hBridge1 : q11EdgeS001G003082P03LogP1 = N3.frac (13041588512524017332329) (970839448062330221359209) := rfl
  have hBridge2 : q11EdgeS001G003082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G003082P03LogY = N3.frac (-114199774573) (985311853203) := rfl
  have hInt4 : (985311853203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985311853203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (970839448062330221359209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114199774573 : Int) * (-114199774573 : Int) * (970839448062330221359209 : Int) = (13041588512524017332329 : Int) * 985311853203 * 985311853203 := rfl
  have hBridge8 : (q11EdgeS001G003082P03LogY * q11EdgeS001G003082P03LogY) = N3.frac (13041588512524017332329) (970839448062330221359209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P03LogY ^ 2) = (q11EdgeS001G003082P03LogY * q11EdgeS001G003082P03LogY) := pow_two q11EdgeS001G003082P03LogY
  have hBridge10 : (q11EdgeS001G003082P03LogY ^ 2) = N3.frac (13041588512524017332329) (970839448062330221359209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (970839448062330221359209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (970839448062330221359209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (13041588512524017332329 : Int) * (970839448062330221359209 : Int) = (13041588512524017332329 : Int) * 1 * 970839448062330221359209 := rfl
  have hBridge15 : (q11EdgeS001G003082P03LogP0 * (q11EdgeS001G003082P03LogY ^ 2)) = N3.frac (13041588512524017332329) (970839448062330221359209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (970839448062330221359209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (970839448062330221359209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13041588512524017332329 : Int) * 970839448062330221359209 = (13041588512524017332329 : Int) * 970839448062330221359209 := rfl
  have hBridge19 : (q11EdgeS001G003082P03LogP0 * (q11EdgeS001G003082P03LogY ^ 2)) = q11EdgeS001G003082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P03LogY ^ 2) 0 q11EdgeS001G003082P03LogP0 q11EdgeS001G003082P03LogP1 q11EdgeS001G003082P03LogP0_exact hBridge19
theorem q11EdgeS001G003082P03LogP2_exact : (q11EdgeS001G003082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G003082P03LogP2 := by
  have hBridge1 : q11EdgeS001G003082P03LogP2 = N3.frac (170083030929998410987056139373477201628564241) (942529233913969979400069607047951993839409105681) := rfl
  have hBridge2 : q11EdgeS001G003082P03LogP1 = N3.frac (13041588512524017332329) (970839448062330221359209) := rfl
  have hBridge3 : q11EdgeS001G003082P03LogY = N3.frac (-114199774573) (985311853203) := rfl
  have hInt4 : (985311853203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985311853203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (970839448062330221359209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114199774573 : Int) * (-114199774573 : Int) * (970839448062330221359209 : Int) = (13041588512524017332329 : Int) * 985311853203 * 985311853203 := rfl
  have hBridge8 : (q11EdgeS001G003082P03LogY * q11EdgeS001G003082P03LogY) = N3.frac (13041588512524017332329) (970839448062330221359209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P03LogY ^ 2) = (q11EdgeS001G003082P03LogY * q11EdgeS001G003082P03LogY) := pow_two q11EdgeS001G003082P03LogY
  have hBridge10 : (q11EdgeS001G003082P03LogY ^ 2) = N3.frac (13041588512524017332329) (970839448062330221359209) := hBridge9.trans hBridge8
  have hInt11 : (970839448062330221359209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (970839448062330221359209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (942529233913969979400069607047951993839409105681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13041588512524017332329 : Int) * (13041588512524017332329 : Int) * (942529233913969979400069607047951993839409105681 : Int) = (170083030929998410987056139373477201628564241 : Int) * 970839448062330221359209 * 970839448062330221359209 := rfl
  have hBridge15 : (q11EdgeS001G003082P03LogP1 * (q11EdgeS001G003082P03LogY ^ 2)) = N3.frac (170083030929998410987056139373477201628564241) (942529233913969979400069607047951993839409105681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (942529233913969979400069607047951993839409105681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (942529233913969979400069607047951993839409105681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (170083030929998410987056139373477201628564241 : Int) * 942529233913969979400069607047951993839409105681 = (170083030929998410987056139373477201628564241 : Int) * 942529233913969979400069607047951993839409105681 := rfl
  have hBridge19 : (q11EdgeS001G003082P03LogP1 * (q11EdgeS001G003082P03LogY ^ 2)) = q11EdgeS001G003082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P03LogY ^ 2) 1 q11EdgeS001G003082P03LogP1 q11EdgeS001G003082P03LogP2 q11EdgeS001G003082P03LogP1_exact hBridge19
theorem q11EdgeS001G003082P03LogP3_exact : (q11EdgeS001G003082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G003082P03LogP3 := by
  have hBridge1 : q11EdgeS001G003082P03LogP3 = N3.frac (2218152902351934409049414491217857272156442241093699679895222647289) (915044561235649550076718375856385651582552945657004499909569390943566329) := rfl
  have hBridge2 : q11EdgeS001G003082P03LogP2 = N3.frac (170083030929998410987056139373477201628564241) (942529233913969979400069607047951993839409105681) := rfl
  have hBridge3 : q11EdgeS001G003082P03LogY = N3.frac (-114199774573) (985311853203) := rfl
  have hInt4 : (985311853203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985311853203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (970839448062330221359209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114199774573 : Int) * (-114199774573 : Int) * (970839448062330221359209 : Int) = (13041588512524017332329 : Int) * 985311853203 * 985311853203 := rfl
  have hBridge8 : (q11EdgeS001G003082P03LogY * q11EdgeS001G003082P03LogY) = N3.frac (13041588512524017332329) (970839448062330221359209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P03LogY ^ 2) = (q11EdgeS001G003082P03LogY * q11EdgeS001G003082P03LogY) := pow_two q11EdgeS001G003082P03LogY
  have hBridge10 : (q11EdgeS001G003082P03LogY ^ 2) = N3.frac (13041588512524017332329) (970839448062330221359209) := hBridge9.trans hBridge8
  have hInt11 : (942529233913969979400069607047951993839409105681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (970839448062330221359209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (915044561235649550076718375856385651582552945657004499909569390943566329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (170083030929998410987056139373477201628564241 : Int) * (13041588512524017332329 : Int) * (915044561235649550076718375856385651582552945657004499909569390943566329 : Int) = (2218152902351934409049414491217857272156442241093699679895222647289 : Int) * 942529233913969979400069607047951993839409105681 * 970839448062330221359209 := rfl
  have hBridge15 : (q11EdgeS001G003082P03LogP2 * (q11EdgeS001G003082P03LogY ^ 2)) = N3.frac (2218152902351934409049414491217857272156442241093699679895222647289) (915044561235649550076718375856385651582552945657004499909569390943566329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (915044561235649550076718375856385651582552945657004499909569390943566329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (915044561235649550076718375856385651582552945657004499909569390943566329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2218152902351934409049414491217857272156442241093699679895222647289 : Int) * 915044561235649550076718375856385651582552945657004499909569390943566329 = (2218152902351934409049414491217857272156442241093699679895222647289 : Int) * 915044561235649550076718375856385651582552945657004499909569390943566329 := rfl
  have hBridge19 : (q11EdgeS001G003082P03LogP2 * (q11EdgeS001G003082P03LogY ^ 2)) = q11EdgeS001G003082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P03LogY ^ 2) 2 q11EdgeS001G003082P03LogP2 q11EdgeS001G003082P03LogP3 q11EdgeS001G003082P03LogP2_exact hBridge19
theorem q11EdgeS001G003082P03LogP4_exact : (q11EdgeS001G003082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G003082P03LogP4 := by
  have hBridge1 : q11EdgeS001G003082P03LogP4 = N3.frac (28928237410334796136624642367935989548238490964362019853229103806154226149831887063906081) (888361356782455137173287936999598835812923541189786204392041739155213003558110791166176226473761) := rfl
  have hBridge2 : q11EdgeS001G003082P03LogP3 = N3.frac (2218152902351934409049414491217857272156442241093699679895222647289) (915044561235649550076718375856385651582552945657004499909569390943566329) := rfl
  have hBridge3 : q11EdgeS001G003082P03LogY = N3.frac (-114199774573) (985311853203) := rfl
  have hInt4 : (985311853203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985311853203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (970839448062330221359209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114199774573 : Int) * (-114199774573 : Int) * (970839448062330221359209 : Int) = (13041588512524017332329 : Int) * 985311853203 * 985311853203 := rfl
  have hBridge8 : (q11EdgeS001G003082P03LogY * q11EdgeS001G003082P03LogY) = N3.frac (13041588512524017332329) (970839448062330221359209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P03LogY ^ 2) = (q11EdgeS001G003082P03LogY * q11EdgeS001G003082P03LogY) := pow_two q11EdgeS001G003082P03LogY
  have hBridge10 : (q11EdgeS001G003082P03LogY ^ 2) = N3.frac (13041588512524017332329) (970839448062330221359209) := hBridge9.trans hBridge8
  have hInt11 : (915044561235649550076718375856385651582552945657004499909569390943566329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (970839448062330221359209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (888361356782455137173287936999598835812923541189786204392041739155213003558110791166176226473761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2218152902351934409049414491217857272156442241093699679895222647289 : Int) * (13041588512524017332329 : Int) * (888361356782455137173287936999598835812923541189786204392041739155213003558110791166176226473761 : Int) = (28928237410334796136624642367935989548238490964362019853229103806154226149831887063906081 : Int) * 915044561235649550076718375856385651582552945657004499909569390943566329 * 970839448062330221359209 := rfl
  have hBridge15 : (q11EdgeS001G003082P03LogP3 * (q11EdgeS001G003082P03LogY ^ 2)) = N3.frac (28928237410334796136624642367935989548238490964362019853229103806154226149831887063906081) (888361356782455137173287936999598835812923541189786204392041739155213003558110791166176226473761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (888361356782455137173287936999598835812923541189786204392041739155213003558110791166176226473761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (888361356782455137173287936999598835812923541189786204392041739155213003558110791166176226473761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28928237410334796136624642367935989548238490964362019853229103806154226149831887063906081 : Int) * 888361356782455137173287936999598835812923541189786204392041739155213003558110791166176226473761 = (28928237410334796136624642367935989548238490964362019853229103806154226149831887063906081 : Int) * 888361356782455137173287936999598835812923541189786204392041739155213003558110791166176226473761 := rfl
  have hBridge19 : (q11EdgeS001G003082P03LogP3 * (q11EdgeS001G003082P03LogY ^ 2)) = q11EdgeS001G003082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P03LogY ^ 2) 3 q11EdgeS001G003082P03LogP3 q11EdgeS001G003082P03LogP4 q11EdgeS001G003082P03LogP3_exact hBridge19
theorem q11EdgeS001G003082P03LogP5_exact : (q11EdgeS001G003082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G003082P03LogP5 := by
  have hBridge1 : q11EdgeS001G003082P03LogP5 = N3.frac (377270168698189805166009537568060578951708660525938279423210162555291681748861886983703233927589540908220992649) (862456249298581561473296813332814589760759980904148439101971407004156023633008017312669543731487146828994569966594215049) := rfl
  have hBridge2 : q11EdgeS001G003082P03LogP4 = N3.frac (28928237410334796136624642367935989548238490964362019853229103806154226149831887063906081) (888361356782455137173287936999598835812923541189786204392041739155213003558110791166176226473761) := rfl
  have hBridge3 : q11EdgeS001G003082P03LogY = N3.frac (-114199774573) (985311853203) := rfl
  have hInt4 : (985311853203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985311853203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (970839448062330221359209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114199774573 : Int) * (-114199774573 : Int) * (970839448062330221359209 : Int) = (13041588512524017332329 : Int) * 985311853203 * 985311853203 := rfl
  have hBridge8 : (q11EdgeS001G003082P03LogY * q11EdgeS001G003082P03LogY) = N3.frac (13041588512524017332329) (970839448062330221359209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P03LogY ^ 2) = (q11EdgeS001G003082P03LogY * q11EdgeS001G003082P03LogY) := pow_two q11EdgeS001G003082P03LogY
  have hBridge10 : (q11EdgeS001G003082P03LogY ^ 2) = N3.frac (13041588512524017332329) (970839448062330221359209) := hBridge9.trans hBridge8
  have hInt11 : (888361356782455137173287936999598835812923541189786204392041739155213003558110791166176226473761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (970839448062330221359209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (862456249298581561473296813332814589760759980904148439101971407004156023633008017312669543731487146828994569966594215049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28928237410334796136624642367935989548238490964362019853229103806154226149831887063906081 : Int) * (13041588512524017332329 : Int) * (862456249298581561473296813332814589760759980904148439101971407004156023633008017312669543731487146828994569966594215049 : Int) = (377270168698189805166009537568060578951708660525938279423210162555291681748861886983703233927589540908220992649 : Int) * 888361356782455137173287936999598835812923541189786204392041739155213003558110791166176226473761 * 970839448062330221359209 := rfl
  have hBridge15 : (q11EdgeS001G003082P03LogP4 * (q11EdgeS001G003082P03LogY ^ 2)) = N3.frac (377270168698189805166009537568060578951708660525938279423210162555291681748861886983703233927589540908220992649) (862456249298581561473296813332814589760759980904148439101971407004156023633008017312669543731487146828994569966594215049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (862456249298581561473296813332814589760759980904148439101971407004156023633008017312669543731487146828994569966594215049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (862456249298581561473296813332814589760759980904148439101971407004156023633008017312669543731487146828994569966594215049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (377270168698189805166009537568060578951708660525938279423210162555291681748861886983703233927589540908220992649 : Int) * 862456249298581561473296813332814589760759980904148439101971407004156023633008017312669543731487146828994569966594215049 = (377270168698189805166009537568060578951708660525938279423210162555291681748861886983703233927589540908220992649 : Int) * 862456249298581561473296813332814589760759980904148439101971407004156023633008017312669543731487146828994569966594215049 := rfl
  have hBridge19 : (q11EdgeS001G003082P03LogP4 * (q11EdgeS001G003082P03LogY ^ 2)) = q11EdgeS001G003082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P03LogY ^ 2) 4 q11EdgeS001G003082P03LogP4 q11EdgeS001G003082P03LogP5 q11EdgeS001G003082P03LogP4_exact hBridge19
theorem q11EdgeS001G003082P03LogP6_exact : (q11EdgeS001G003082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G003082P03LogP6 := by
  have hBridge1 : q11EdgeS001G003082P03LogP6 = N3.frac (4920202298212310265617085458464447845439258680742526202551991685435799343692863647393829090156361653500154660468442628681125299049521) (837306549046942399255127275563638616698574226873753514238903720494327343685374498117489036949748537498175511356120153457278543476456037222536241) := rfl
  have hBridge2 : q11EdgeS001G003082P03LogP5 = N3.frac (377270168698189805166009537568060578951708660525938279423210162555291681748861886983703233927589540908220992649) (862456249298581561473296813332814589760759980904148439101971407004156023633008017312669543731487146828994569966594215049) := rfl
  have hBridge3 : q11EdgeS001G003082P03LogY = N3.frac (-114199774573) (985311853203) := rfl
  have hInt4 : (985311853203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985311853203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (970839448062330221359209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114199774573 : Int) * (-114199774573 : Int) * (970839448062330221359209 : Int) = (13041588512524017332329 : Int) * 985311853203 * 985311853203 := rfl
  have hBridge8 : (q11EdgeS001G003082P03LogY * q11EdgeS001G003082P03LogY) = N3.frac (13041588512524017332329) (970839448062330221359209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P03LogY ^ 2) = (q11EdgeS001G003082P03LogY * q11EdgeS001G003082P03LogY) := pow_two q11EdgeS001G003082P03LogY
  have hBridge10 : (q11EdgeS001G003082P03LogY ^ 2) = N3.frac (13041588512524017332329) (970839448062330221359209) := hBridge9.trans hBridge8
  have hInt11 : (862456249298581561473296813332814589760759980904148439101971407004156023633008017312669543731487146828994569966594215049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (970839448062330221359209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (837306549046942399255127275563638616698574226873753514238903720494327343685374498117489036949748537498175511356120153457278543476456037222536241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (377270168698189805166009537568060578951708660525938279423210162555291681748861886983703233927589540908220992649 : Int) * (13041588512524017332329 : Int) * (837306549046942399255127275563638616698574226873753514238903720494327343685374498117489036949748537498175511356120153457278543476456037222536241 : Int) = (4920202298212310265617085458464447845439258680742526202551991685435799343692863647393829090156361653500154660468442628681125299049521 : Int) * 862456249298581561473296813332814589760759980904148439101971407004156023633008017312669543731487146828994569966594215049 * 970839448062330221359209 := rfl
  have hBridge15 : (q11EdgeS001G003082P03LogP5 * (q11EdgeS001G003082P03LogY ^ 2)) = N3.frac (4920202298212310265617085458464447845439258680742526202551991685435799343692863647393829090156361653500154660468442628681125299049521) (837306549046942399255127275563638616698574226873753514238903720494327343685374498117489036949748537498175511356120153457278543476456037222536241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (837306549046942399255127275563638616698574226873753514238903720494327343685374498117489036949748537498175511356120153457278543476456037222536241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (837306549046942399255127275563638616698574226873753514238903720494327343685374498117489036949748537498175511356120153457278543476456037222536241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4920202298212310265617085458464447845439258680742526202551991685435799343692863647393829090156361653500154660468442628681125299049521 : Int) * 837306549046942399255127275563638616698574226873753514238903720494327343685374498117489036949748537498175511356120153457278543476456037222536241 = (4920202298212310265617085458464447845439258680742526202551991685435799343692863647393829090156361653500154660468442628681125299049521 : Int) * 837306549046942399255127275563638616698574226873753514238903720494327343685374498117489036949748537498175511356120153457278543476456037222536241 := rfl
  have hBridge19 : (q11EdgeS001G003082P03LogP5 * (q11EdgeS001G003082P03LogY ^ 2)) = q11EdgeS001G003082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P03LogY ^ 2) 5 q11EdgeS001G003082P03LogP5 q11EdgeS001G003082P03LogP6 q11EdgeS001G003082P03LogP5_exact hBridge19
def q11EdgeS001G003082P03LogPositive : QI := ⟨((634112337377 : Rat) / 549755813888), ((1268224674759 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G003082P03LogPositive_exact : logPos q11EdgeS001G003082P03LogArgument q11EdgeS001G003082P03LogK = q11EdgeS001G003082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G003082P03LogArgument q11EdgeS001G003082P03LogK q11EdgeS001G003082P03LogDown q11EdgeS001G003082P03LogUp q11EdgeS001G003082P03LogY q11EdgeS001G003082P03LogH0 q11EdgeS001G003082P03LogP6 q11EdgeS001G003082P03LogPositive
    q11EdgeS001G003082P03LogDown_exact q11EdgeS001G003082P03LogUp_exact q11EdgeS001G003082P03LogY_exact q11EdgeS001G003082P03LogH0_exact q11EdgeS001G003082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082P03LogDown = N3.frac (435556039315) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G003082P03LogUp = N3.frac (871112078631) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G003082P03LogY = N3.frac (-114199774573) (985311853203) := rfl
  have hBridge7 : q11EdgeS001G003082P03LogH0 = N3.frac (37060508909360537131480491363355641485559733233498048908321601709018309935867510988308935593967504156860230652480118224652) (36893961775550433463024363681459290784210288072010794339362110188511118788745342962819752704069172392129212159682085865985) := rfl
  have hBridge8 : q11EdgeS001G003082P03LogP6 = N3.frac (4920202298212310265617085458464447845439258680742526202551991685435799343692863647393829090156361653500154660468442628681125299049521) (837306549046942399255127275563638616698574226873753514238903720494327343685374498117489036949748537498175511356120153457278543476456037222536241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (435556039315 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 435556039314 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G003082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (985311853203 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 985311853202 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-114199774573 : Int) * 1 < (0 : Int) * 985311853203 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 114199774572 rfl
  have hBridge16 : q11EdgeS001G003082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G003082P03LogY) = N3.frac (114199774573) (985311853203) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-114199774573) (985311853203))
  have hInt18 : (985311853203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (36893961775550433463024363681459290784210288072010794339362110188511118788745342962819752704069172392129212159682085865985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (36352057849068241930842480756118501373992298111091441685136982878722578133109546533931745263300566688791318644088717983934253450999955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-114199774573 : Int) * (37060508909360537131480491363355641485559733233498048908321601709018309935867510988308935593967504156860230652480118224652 : Int) * (36352057849068241930842480756118501373992298111091441685136982878722578133109546533931745263300566688791318644088717983934253450999955 : Int) = (-4232301763009631429997268175442487690478728369991493557565655658956182535805515842059480883312664833400878771982014204619647371373596 : Int) * 985311853203 * 36893961775550433463024363681459290784210288072010794339362110188511118788745342962819752704069172392129212159682085865985 := rfl
  have hBridge22 : (q11EdgeS001G003082P03LogY * q11EdgeS001G003082P03LogH0) = N3.frac (-4232301763009631429997268175442487690478728369991493557565655658956182535805515842059480883312664833400878771982014204619647371373596) (36352057849068241930842480756118501373992298111091441685136982878722578133109546533931745263300566688791318644088717983934253450999955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (36352057849068241930842480756118501373992298111091441685136982878722578133109546533931745263300566688791318644088717983934253450999955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36352057849068241930842480756118501373992298111091441685136982878722578133109546533931745263300566688791318644088717983934253450999955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4232301763009631429997268175442487690478728369991493557565655658956182535805515842059480883312664833400878771982014204619647371373596 : Int) * (36352057849068241930842480756118501373992298111091441685136982878722578133109546533931745263300566688791318644088717983934253450999955 : Int) = (-8464603526019262859994536350884975380957456739982987115131311317912365071611031684118961766625329666801757543964028409239294742747192 : Int) * 1 * 36352057849068241930842480756118501373992298111091441685136982878722578133109546533931745263300566688791318644088717983934253450999955 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G003082P03LogY * q11EdgeS001G003082P03LogH0)) = N3.frac (-8464603526019262859994536350884975380957456739982987115131311317912365071611031684118961766625329666801757543964028409239294742747192) (36352057849068241930842480756118501373992298111091441685136982878722578133109546533931745263300566688791318644088717983934253450999955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (985311853203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (837306549046942399255127275563638616698574226873753514238903720494327343685374498117489036949748537498175511356120153457278543476456037222536241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (825008067540451428850864582685241221781047553128831040235368072919357206255552646507219157821992473867166250325650920098927869161755504234494732535539429923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (114199774573 : Int) * (4920202298212310265617085458464447845439258680742526202551991685435799343692863647393829090156361653500154660468442628681125299049521 : Int) * (825008067540451428850864582685241221781047553128831040235368072919357206255552646507219157821992473867166250325650920098927869161755504234494732535539429923 : Int) = (561885993309402353227004912093916298684078887505029868585983187788938612313786377881201841047146194151579198646131502775768053451422509363629533 : Int) * 985311853203 * 837306549046942399255127275563638616698574226873753514238903720494327343685374498117489036949748537498175511356120153457278543476456037222536241 := rfl
  have hBridge32 : ((-q11EdgeS001G003082P03LogY) * q11EdgeS001G003082P03LogP6) = N3.frac (561885993309402353227004912093916298684078887505029868585983187788938612313786377881201841047146194151579198646131502775768053451422509363629533) (825008067540451428850864582685241221781047553128831040235368072919357206255552646507219157821992473867166250325650920098927869161755504234494732535539429923) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (985311853203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (985311853203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (970839448062330221359209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-114199774573 : Int) * (-114199774573 : Int) * (970839448062330221359209 : Int) = (13041588512524017332329 : Int) * 985311853203 * 985311853203 := rfl
  have hBridge37 : (q11EdgeS001G003082P03LogY * q11EdgeS001G003082P03LogY) = N3.frac (13041588512524017332329) (970839448062330221359209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G003082P03LogY ^ 2) = (q11EdgeS001G003082P03LogY * q11EdgeS001G003082P03LogY) := pow_two q11EdgeS001G003082P03LogY
  have hBridge39 : (q11EdgeS001G003082P03LogY ^ 2) = N3.frac (13041588512524017332329) (970839448062330221359209) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (970839448062330221359209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (970839448062330221359209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 970839448062330221359209 - (13041588512524017332329 : Int) * 1) * (970839448062330221359209 : Int) = (957797859549806204026880 : Int) * 1 * 970839448062330221359209 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G003082P03LogY ^ 2)) = N3.frac (957797859549806204026880) (970839448062330221359209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (825008067540451428850864582685241221781047553128831040235368072919357206255552646507219157821992473867166250325650920098927869161755504234494732535539429923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (970839448062330221359209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (813925477357440643655455616471503425409807565702830489851647294321582518127824110426213331827811060920468966778886039427800573094334626770789992102216335360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (957797859549806204026880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (561885993309402353227004912093916298684078887505029868585983187788938612313786377881201841047146194151579198646131502775768053451422509363629533 : Int) * 970839448062330221359209 * (813925477357440643655455616471503425409807565702830489851647294321582518127824110426213331827811060920468966778886039427800573094334626770789992102216335360 : Int) = (561885993309402353227004912093916298684078887505029868585983187788938612313786377881201841047146194151579198646131502775768053451422509363629533 : Int) * 825008067540451428850864582685241221781047553128831040235368072919357206255552646507219157821992473867166250325650920098927869161755504234494732535539429923 * (957797859549806204026880 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G003082P03LogY) * q11EdgeS001G003082P03LogP6) / ((1 : Rat) - (q11EdgeS001G003082P03LogY ^ 2))) = N3.frac (561885993309402353227004912093916298684078887505029868585983187788938612313786377881201841047146194151579198646131502775768053451422509363629533) (813925477357440643655455616471503425409807565702830489851647294321582518127824110426213331827811060920468966778886039427800573094334626770789992102216335360) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (813925477357440643655455616471503425409807565702830489851647294321582518127824110426213331827811060920468966778886039427800573094334626770789992102216335360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (406962738678720321827727808235751712704903782851415244925823647160791259063912055213106665913905530460234483389443019713900286547167313385394996051108167680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (561885993309402353227004912093916298684078887505029868585983187788938612313786377881201841047146194151579198646131502775768053451422509363629533 : Int) * (406962738678720321827727808235751712704903782851415244925823647160791259063912055213106665913905530460234483389443019713900286547167313385394996051108167680 : Int) = (561885993309402353227004912093916298684078887505029868585983187788938612313786377881201841047146194151579198646131502775768053451422509363629533 : Int) * 1 * 813925477357440643655455616471503425409807565702830489851647294321582518127824110426213331827811060920468966778886039427800573094334626770789992102216335360 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G003082P03LogY) * q11EdgeS001G003082P03LogP6) / ((1 : Rat) - (q11EdgeS001G003082P03LogY ^ 2)))) = N3.frac (561885993309402353227004912093916298684078887505029868585983187788938612313786377881201841047146194151579198646131502775768053451422509363629533) (406962738678720321827727808235751712704903782851415244925823647160791259063912055213106665913905530460234483389443019713900286547167313385394996051108167680) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G003082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G003082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G003082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G003082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((871112078631 : Int) * 549755813888 - (435556039315 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G003082P03LogUp - q11EdgeS001G003082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (871112078630 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (435556039315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (871112078630 : Int) = (1 : Int) * 1099511627776 * (435556039315 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G003082P03LogUp - q11EdgeS001G003082P03LogDown) / q11EdgeS001G003082P03LogDown) = N3.frac (1) (871112078630) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (36352057849068241930842480756118501373992298111091441685136982878722578133109546533931745263300566688791318644088717983934253450999955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (406962738678720321827727808235751712704903782851415244925823647160791259063912055213106665913905530460234483389443019713900286547167313385394996051108167680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (6267226175652292956147008246830576375655518255911794771857684166276185389584245650281842655074145169087611044197422503594064412826376626135082939187065782272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-8464603526019262859994536350884975380957456739982987115131311317912365071611031684118961766625329666801757543964028409239294742747192 : Int) * 406962738678720321827727808235751712704903782851415244925823647160791259063912055213106665913905530460234483389443019713900286547167313385394996051108167680 - (561885993309402353227004912093916298684078887505029868585983187788938612313786377881201841047146194151579198646131502775768053451422509363629533 : Int) * 36352057849068241930842480756118501373992298111091441685136982878722578133109546533931745263300566688791318644088717983934253450999955) * (6267226175652292956147008246830576375655518255911794771857684166276185389584245650281842655074145169087611044197422503594064412826376626135082939187065782272 : Int) = (-1459328245057271657089916900191262177122435397965986307331093196478791819392432236362911465088092259457603602533341020167767670034404043360020580059758148581 : Int) * 36352057849068241930842480756118501373992298111091441685136982878722578133109546533931745263300566688791318644088717983934253450999955 * 406962738678720321827727808235751712704903782851415244925823647160791259063912055213106665913905530460234483389443019713900286547167313385394996051108167680 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G003082P03LogY * q11EdgeS001G003082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G003082P03LogY) * q11EdgeS001G003082P03LogP6) / ((1 : Rat) - (q11EdgeS001G003082P03LogY ^ 2))))) = N3.frac (-1459328245057271657089916900191262177122435397965986307331093196478791819392432236362911465088092259457603602533341020167767670034404043360020580059758148581) (6267226175652292956147008246830576375655518255911794771857684166276185389584245650281842655074145169087611044197422503594064412826376626135082939187065782272) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G003082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (6267226175652292956147008246830576375655518255911794771857684166276185389584245650281842655074145169087611044197422503594064412826376626135082939187065782272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2988446319414278486321930049338615596606978538471124063423959811342327780525324654713555648362228951019101640795432330891639906323612511699239224999936000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1459328245057271657089916900191262177122435397965986307331093196478791819392432236362911465088092259457603602533341020167767670034404043360020580059758148581 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 6267226175652292956147008246830576375655518255911794771857684166276185389584245650281842655074145169087611044197422503594064412826376626135082939187065782272) * (2988446319414278486321930049338615596606978538471124063423959811342327780525324654713555648362228951019101640795432330891639906323612511699239224999936000000000000000000000 : Int) = (3447004347854842753080509903685563095960067014487901036449787765439269045472989493739962414417183917891788471924940501475671752625097235248690253976757631671800743921878999 : Int) * 6267226175652292956147008246830576375655518255911794771857684166276185389584245650281842655074145169087611044197422503594064412826376626135082939187065782272 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G003082P03LogY * q11EdgeS001G003082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G003082P03LogY) * q11EdgeS001G003082P03LogP6) / ((1 : Rat) - (q11EdgeS001G003082P03LogY ^ 2))))) + ((q11EdgeS001G003082P03LogK : Rat) * L2.lo)) = N3.frac (3447004347854842753080509903685563095960067014487901036449787765439269045472989493739962414417183917891788471924940501475671752625097235248690253976757631671800743921878999) (2988446319414278486321930049338615596606978538471124063423959811342327780525324654713555648362228951019101640795432330891639906323612511699239224999936000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (36352057849068241930842480756118501373992298111091441685136982878722578133109546533931745263300566688791318644088717983934253450999955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (406962738678720321827727808235751712704903782851415244925823647160791259063912055213106665913905530460234483389443019713900286547167313385394996051108167680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (31336130878261464780735041234152881878277591279558973859288420831380926947921228251409213275370725845438055220987112517970322064131883130675414695935328911360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-8464603526019262859994536350884975380957456739982987115131311317912365071611031684118961766625329666801757543964028409239294742747192 : Int) * 406962738678720321827727808235751712704903782851415244925823647160791259063912055213106665913905530460234483389443019713900286547167313385394996051108167680 + (561885993309402353227004912093916298684078887505029868585983187788938612313786377881201841047146194151579198646131502775768053451422509363629533 : Int) * 36352057849068241930842480756118501373992298111091441685136982878722578133109546533931745263300566688791318644088717983934253450999955) * (31336130878261464780735041234152881878277591279558973859288420831380926947921228251409213275370725845438055220987112517970322064131883130675414695935328911360 : Int) = (-7296641225199827842479936538559352129149713879832583387979691382631717686042664635518234223246756213766757498767361904247334098744551936568583833856791794823 : Int) * 36352057849068241930842480756118501373992298111091441685136982878722578133109546533931745263300566688791318644088717983934253450999955 * 406962738678720321827727808235751712704903782851415244925823647160791259063912055213106665913905530460234483389443019713900286547167313385394996051108167680 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G003082P03LogY * q11EdgeS001G003082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G003082P03LogY) * q11EdgeS001G003082P03LogP6) / ((1 : Rat) - (q11EdgeS001G003082P03LogY ^ 2))))) = N3.frac (-7296641225199827842479936538559352129149713879832583387979691382631717686042664635518234223246756213766757498767361904247334098744551936568583833856791794823) (31336130878261464780735041234152881878277591279558973859288420831380926947921228251409213275370725845438055220987112517970322064131883130675414695935328911360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (31336130878261464780735041234152881878277591279558973859288420831380926947921228251409213275370725845438055220987112517970322064131883130675414695935328911360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (871112078630 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (31336130878261464780735041234152881878277591279558973859288420831380926947921228251409213275370725845438055220987112517970322064131883130675414695935328911360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7296641225199827842479936538559352129149713879832583387979691382631717686042664635518234223246756213766757498767361904247334098744551936568583833856791794823 : Int) * 871112078630 + (1 : Int) * 31336130878261464780735041234152881878277591279558973859288420831380926947921228251409213275370725845438055220987112517970322064131883130675414695935328911360) * (31336130878261464780735041234152881878277591279558973859288420831380926947921228251409213275370725845438055220987112517970322064131883130675414695935328911360 : Int) = (-7296641225163855283211163832550093655238025051987042220156659501617230895983195101667441464607712552920198533352459337588628563584946636142958758477534319751 : Int) * 31336130878261464780735041234152881878277591279558973859288420831380926947921228251409213275370725845438055220987112517970322064131883130675414695935328911360 * 871112078630 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G003082P03LogY * q11EdgeS001G003082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G003082P03LogY) * q11EdgeS001G003082P03LogP6) / ((1 : Rat) - (q11EdgeS001G003082P03LogY ^ 2))))) + ((q11EdgeS001G003082P03LogUp - q11EdgeS001G003082P03LogDown) / q11EdgeS001G003082P03LogDown)) = N3.frac (-7296641225163855283211163832550093655238025051987042220156659501617230895983195101667441464607712552920198533352459337588628563584946636142958758477534319751) (31336130878261464780735041234152881878277591279558973859288420831380926947921228251409213275370725845438055220987112517970322064131883130675414695935328911360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G003082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (31336130878261464780735041234152881878277591279558973859288420831380926947921228251409213275370725845438055220987112517970322064131883130675414695935328911360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2988446319414278486321930049338615596606978538471124063423959811342327780525324654713555648362228951019101640795432330891639906323612511699239224999936000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7296641225163855283211163832550093655238025051987042220156659501617230895983195101667441464607712552920198533352459337588628563584946636142958758477534319751 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 31336130878261464780735041234152881878277591279558973859288420831380926947921228251409213275370725845438055220987112517970322064131883130675414695935328911360) * (2988446319414278486321930049338615596606978538471124063423959811342327780525324654713555648362228951019101640795432330891639906323612511699239224999936000000000000000000000 : Int) = (3447004347866525549778230710776583695319161826910767388555439779536086648460044597214567756779453433966029910396256573457205365546721209638060675000080708817887515828910121 : Int) * 31336130878261464780735041234152881878277591279558973859288420831380926947921228251409213275370725845438055220987112517970322064131883130675414695935328911360 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G003082P03LogY * q11EdgeS001G003082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G003082P03LogY) * q11EdgeS001G003082P03LogP6) / ((1 : Rat) - (q11EdgeS001G003082P03LogY ^ 2))))) + ((q11EdgeS001G003082P03LogUp - q11EdgeS001G003082P03LogDown) / q11EdgeS001G003082P03LogDown)) + ((q11EdgeS001G003082P03LogK : Rat) * L2.hi)) = N3.frac (3447004347866525549778230710776583695319161826910767388555439779536086648460044597214567756779453433966029910396256573457205365546721209638060675000080708817887515828910121) (2988446319414278486321930049338615596606978538471124063423959811342327780525324654713555648362228951019101640795432330891639906323612511699239224999936000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2988446319414278486321930049338615596606978538471124063423959811342327780525324654713555648362228951019101640795432330891639906323612511699239224999936000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1268224674754 : Int) * 2988446319414278486321930049338615596606978538471124063423959811342327780525324654713555648362228951019101640795432330891639906323612511699239224999936000000000000000000000 ≤ (3447004347854842753080509903685563095960067014487901036449787765439269045472989493739962414417183917891788471924940501475671752625097235248690253976757631671800743921878999 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1865760104859508021397523490690349674437051887869354717469534249627886618615771157829575722486697751008101175599451776932956678471939327228781599276544146672916370999476224 rfl
  have hInt115 : (3447004347854842753080509903685563095960067014487901036449787765439269045472989493739962414417183917891788471924940501475671752625097235248690253976757631671800743921878999 : Int) * 1099511627776 < ((1268224674754 : Int)+1) * 2988446319414278486321930049338615596606978538471124063423959811342327780525324654713555648362228951019101640795432330891639906323612511699239224999936000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1122686214554770464924406558648265922169926650601769345954425561714441161909553496883979925875531200011000465195980553958683227851673184470457625723391853327083629000523775 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G003082P03LogY * q11EdgeS001G003082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G003082P03LogY) * q11EdgeS001G003082P03LogP6) / ((1 : Rat) - (q11EdgeS001G003082P03LogY ^ 2))))) + ((q11EdgeS001G003082P03LogK : Rat) * L2.lo))) = N3.frac (1268224674754) 1099511627776 := root129_rdn_cert (1268224674754 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2988446319414278486321930049338615596606978538471124063423959811342327780525324654713555648362228951019101640795432330891639906323612511699239224999936000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1268224674759 : Int)-1) * 2988446319414278486321930049338615596606978538471124063423959811342327780525324654713555648362228951019101640795432330891639906323612511699239224999936000000000000000000000 < (3447004347866525549778230710776583695319161826910767388555439779536086648460044597214567756779453433966029910396256573457205365546721209638060675000080708817887515828910121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2757345641289476109942345887801366844992306981369469613178516125926052174485905998900077833450783224960178001824131009679480243420696531612232912915891274713933060711120895 rfl
  have hInt119 : (3447004347866525549778230710776583695319161826910767388555439779536086648460044597214567756779453433966029910396256573457205365546721209638060675000080708817887515828910121 : Int) * 1099511627776 ≤ (1268224674759 : Int) * 2988446319414278486321930049338615596606978538471124063423959811342327780525324654713555648362228951019101640795432330891639906323612511699239224999936000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 231100678124802376379584161537248751614671557101654450245443685416275606039418655813477814911445726058923638971301321212159662902915980087006312084044725286066939288879104 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G003082P03LogY * q11EdgeS001G003082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G003082P03LogY) * q11EdgeS001G003082P03LogP6) / ((1 : Rat) - (q11EdgeS001G003082P03LogY ^ 2))))) + ((q11EdgeS001G003082P03LogUp - q11EdgeS001G003082P03LogDown) / q11EdgeS001G003082P03LogDown)) + ((q11EdgeS001G003082P03LogK : Rat) * L2.hi))) = N3.frac (1268224674759) 1099511627776 := root129_rup_cert (1268224674759 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G003082P03LogPositive.lo = N3.frac (634112337377) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G003082P03LogPositive.hi = N3.frac (1268224674759) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1268224674754 : Int) * 549755813888 = (634112337377 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G003082P03LogY * q11EdgeS001G003082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G003082P03LogY) * q11EdgeS001G003082P03LogP6) / ((1 : Rat) - (q11EdgeS001G003082P03LogY ^ 2))))) + ((q11EdgeS001G003082P03LogK : Rat) * L2.lo))) = q11EdgeS001G003082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1268224674759 : Int) * 1099511627776 = (1268224674759 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G003082P03LogY * q11EdgeS001G003082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G003082P03LogY) * q11EdgeS001G003082P03LogP6) / ((1 : Rat) - (q11EdgeS001G003082P03LogY ^ 2))))) + ((q11EdgeS001G003082P03LogUp - q11EdgeS001G003082P03LogDown) / q11EdgeS001G003082P03LogDown)) + ((q11EdgeS001G003082P03LogK : Rat) * L2.hi))) = q11EdgeS001G003082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G003082P03LogValue : QI := ⟨((634112337377 : Rat) / 549755813888), ((1268224674759 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G003082P03LogValue_exact : logI q11EdgeS001G003082P03LogArgument = q11EdgeS001G003082P03LogValue := by
  refine q11LogI082_exact q11EdgeS001G003082P03LogArgument q11EdgeS001G003082P03LogK q11EdgeS001G003082P03LogPositive q11EdgeS001G003082P03LogValue q11EdgeS001G003082P03LogK_exact q11EdgeS001G003082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082P03LogArgument = N3.frac (19385692551963627956885533993624012826881) (6117121693133221258455801010744876562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6117121693133221258455801010744876562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6117121693133221258455801010744876562499 rfl
  have hInt7 : (0 : Int) * 6117121693133221258455801010744876562500 < (19385692551963627956885533993624012826881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19385692551963627956885533993624012826880 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G003082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G003082P03LogPositive.lo = N3.frac (634112337377) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G003082P03LogPositive.hi = N3.frac (1268224674759) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G003082P03LogValue.lo = N3.frac (634112337377) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G003082P03LogValue.hi = N3.frac (1268224674759) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (634112337377 : Int) * 549755813888 = (634112337377 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G003082P03LogPositive.lo = q11EdgeS001G003082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1268224674759 : Int) * 1099511627776 = (1268224674759 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G003082P03LogPositive.hi = q11EdgeS001G003082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G003082P03AtanMagnitude : Rat := ((139104409064434111359 : Rat) / 5971258728125000000)
def q11EdgeS001G003082P03AtanReduced : Rat := ((5971258728125000000 : Rat) / 139104409064434111359)
def q11EdgeS001G003082P03AtanRatio : Rat := ((5971258728125000000 : Rat) / 139104409064434111359)
def q11EdgeS001G003082P03AtanDown : Rat := ((47198133029 : Rat) / 1099511627776)
def q11EdgeS001G003082P03AtanUp : Rat := ((23599066515 : Rat) / 549755813888)
def q11EdgeS001G003082P03AtanIndex : Nat := 0
theorem q11EdgeS001G003082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G003082P03AtanArgument = q11EdgeS001G003082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G003082P03AtanArgument = N3.frac (139104409064434111359) (5971258728125000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5971258728125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5971258728124999999 rfl
  have hInt5 : (0 : Int) * 5971258728125000000 ≤ (139104409064434111359 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139104409064434111359 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G003082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G003082P03AtanMagnitude = N3.frac (139104409064434111359) (5971258728125000000) := rfl
  have hInt8 : (5971258728125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5971258728125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (139104409064434111359 : Int) * 5971258728125000000 = (139104409064434111359 : Int) * 5971258728125000000 := rfl
  have hBridge11 : q11EdgeS001G003082P03AtanArgument = q11EdgeS001G003082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G003082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G003082P03AtanMagnitude = q11EdgeS001G003082P03AtanReduced := by
  have hBridge1 : q11EdgeS001G003082P03AtanMagnitude = N3.frac (139104409064434111359) (5971258728125000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5971258728125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5971258728124999999 rfl
  have hInt5 : (1 : Int) * 5971258728125000000 < (139104409064434111359 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 133133150336309111358 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G003082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5971258728125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (139104409064434111359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (139104409064434111359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5971258728125000000 * (139104409064434111359 : Int) = (5971258728125000000 : Int) * 1 * (139104409064434111359 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G003082P03AtanMagnitude) = N3.frac (5971258728125000000) (139104409064434111359) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G003082P03AtanReduced = N3.frac (5971258728125000000) (139104409064434111359) := rfl
  have hInt14 : (139104409064434111359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (139104409064434111359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5971258728125000000 : Int) * 139104409064434111359 = (5971258728125000000 : Int) * 139104409064434111359 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G003082P03AtanMagnitude) = q11EdgeS001G003082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G003082P03AtanIndex_exact : atIdx q11EdgeS001G003082P03AtanReduced = q11EdgeS001G003082P03AtanIndex := by
  have hBridge1 : q11EdgeS001G003082P03AtanReduced = N3.frac (5971258728125000000) (139104409064434111359) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (139104409064434111359 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 139104409064434111358 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (5971258728125000000 : Int) * 8 < (1 : Int) * 139104409064434111359 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91334339239434111358 rfl
  have hBridge13 : q11EdgeS001G003082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G003082P03AtanIndex]
theorem q11EdgeS001G003082P03AtanRatio_exact : (q11EdgeS001G003082P03AtanReduced - (q11EdgeS001G003082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G003082P03AtanReduced * ((q11EdgeS001G003082P03AtanIndex : Rat) / 4)) = q11EdgeS001G003082P03AtanRatio := by
  have hBridge1 : q11EdgeS001G003082P03AtanReduced = N3.frac (5971258728125000000) (139104409064434111359) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G003082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G003082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G003082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G003082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (139104409064434111359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (139104409064434111359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5971258728125000000 : Int) * 1 - (0 : Int) * 139104409064434111359) * (139104409064434111359 : Int) = (5971258728125000000 : Int) * 139104409064434111359 * 1 := rfl
  have hBridge16 : (q11EdgeS001G003082P03AtanReduced - ((q11EdgeS001G003082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (5971258728125000000) (139104409064434111359) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (139104409064434111359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5971258728125000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 139104409064434111359 * 1 := rfl
  have hBridge22 : (q11EdgeS001G003082P03AtanReduced * ((q11EdgeS001G003082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G003082P03AtanReduced * ((q11EdgeS001G003082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (139104409064434111359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (139104409064434111359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5971258728125000000 : Int) * 1 * (139104409064434111359 : Int) = (5971258728125000000 : Int) * 139104409064434111359 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G003082P03AtanReduced - ((q11EdgeS001G003082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G003082P03AtanReduced * ((q11EdgeS001G003082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (5971258728125000000) (139104409064434111359) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G003082P03AtanRatio = N3.frac (5971258728125000000) (139104409064434111359) := rfl
  have hInt35 : (139104409064434111359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (139104409064434111359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (5971258728125000000 : Int) * 139104409064434111359 = (5971258728125000000 : Int) * 139104409064434111359 := rfl
  have hBridge38 : ((q11EdgeS001G003082P03AtanReduced - ((q11EdgeS001G003082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G003082P03AtanReduced * ((q11EdgeS001G003082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G003082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G003082P03AtanDown_exact : rdn q11EdgeS001G003082P03AtanRatio = q11EdgeS001G003082P03AtanDown := by
  have hBridge1 : q11EdgeS001G003082P03AtanRatio = N3.frac (5971258728125000000) (139104409064434111359) := rfl
  have hInt2 : 0 < (139104409064434111359 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (47198133029 : Int) * 139104409064434111359 ≤ (5971258728125000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88771561872518023589 rfl
  have hInt4 : (5971258728125000000 : Int) * 1099511627776 < ((47198133029 : Int)+1) * 139104409064434111359 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50332847191916087769 rfl
  have hBridge5 : (rdn q11EdgeS001G003082P03AtanRatio) = N3.frac (47198133029) 1099511627776 := root129_rdn_cert (47198133029 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G003082P03AtanDown = N3.frac (47198133029) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (47198133029 : Int) * 1099511627776 = (47198133029 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G003082P03AtanRatio) = q11EdgeS001G003082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G003082P03AtanUp_exact : rup q11EdgeS001G003082P03AtanRatio = q11EdgeS001G003082P03AtanUp := by
  have hBridge1 : q11EdgeS001G003082P03AtanRatio = N3.frac (5971258728125000000) (139104409064434111359) := rfl
  have hInt2 : 0 < (139104409064434111359 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((47198133030 : Int)-1) * 139104409064434111359 < (5971258728125000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88771561872518023588 rfl
  have hInt4 : (5971258728125000000 : Int) * 1099511627776 ≤ (47198133030 : Int) * 139104409064434111359 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50332847191916087770 rfl
  have hBridge5 : (rup q11EdgeS001G003082P03AtanRatio) = N3.frac (47198133030) 1099511627776 := root129_rup_cert (47198133030 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G003082P03AtanUp = N3.frac (23599066515) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (47198133030 : Int) * 549755813888 = (23599066515 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G003082P03AtanRatio) = q11EdgeS001G003082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G003082P03AtanH0 : Rat := ((8942006104420310927050798465480287901659375104641744225941555116911581599569013832446340574830665457879173327763604015849693 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G003082P03AtanH1 : Rat := ((2464341004191823596844686392933667116938538935038886046091983287708052434942486792758712959702491867 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G003082P03AtanH2 : Rat := ((1222815733684719345427353422143839597957714680110431376196327741945841605293 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G003082P03AtanH3 : Rat := ((144481607553994395121047624102529163445784102070095 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G003082P03AtanH4 : Rat := ((13278135041908112295334367 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G003082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G003082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G003082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G003082P03AtanP1 : Rat := ((2227663761423180714841 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G003082P03AtanP2 : Rat := ((4962485833958073806789823071415339757655281 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G003082P03AtanP3 : Rat := ((11054749858884292515351718305774422804436649486229290515638725321 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G003082P03AtanP4 : Rat := ((24626265652234559276243657820207084841310799741207932294310858711865049552042827188961 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G003082P03AtanP5 : Rat := ((54859039572663317074071370635684955122088338339215728419715657014338909996710693766591289383992146564070201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G003082P03AtanP6 : Rat := ((122207494442502285281811714774338671110249337851212150808957545751114038185200957424452800205798463054781542552999230665686553041 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G003082P03AtanH6_exact : hsum (-q11EdgeS001G003082P03AtanDown ^ 2) 6 0 = q11EdgeS001G003082P03AtanH6 := by
  have hBridge1 : q11EdgeS001G003082P03AtanDown = N3.frac (47198133029) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47198133029 : Int) * (47198133029 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2227663761423180714841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G003082P03AtanDown * q11EdgeS001G003082P03AtanDown) = N3.frac (2227663761423180714841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P03AtanDown ^ 2) = (q11EdgeS001G003082P03AtanDown * q11EdgeS001G003082P03AtanDown) := pow_two q11EdgeS001G003082P03AtanDown
  have hBridge8 : (q11EdgeS001G003082P03AtanDown ^ 2) = N3.frac (2227663761423180714841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082P03AtanDown ^ 2)) = N3.frac (-2227663761423180714841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2227663761423180714841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G003082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G003082P03AtanH5_exact : hsum (-q11EdgeS001G003082P03AtanDown ^ 2) 5 1 = q11EdgeS001G003082P03AtanH5 := by
  have hBridge1 : q11EdgeS001G003082P03AtanDown = N3.frac (47198133029) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47198133029 : Int) * (47198133029 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2227663761423180714841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G003082P03AtanDown * q11EdgeS001G003082P03AtanDown) = N3.frac (2227663761423180714841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P03AtanDown ^ 2) = (q11EdgeS001G003082P03AtanDown * q11EdgeS001G003082P03AtanDown) := pow_two q11EdgeS001G003082P03AtanDown
  have hBridge8 : (q11EdgeS001G003082P03AtanDown ^ 2) = N3.frac (2227663761423180714841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082P03AtanDown ^ 2)) = N3.frac (-2227663761423180714841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2227663761423180714841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2227663761423180714841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G003082P03AtanDown ^ 2)) * q11EdgeS001G003082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G003082P03AtanDown ^ 2)) * q11EdgeS001G003082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G003082P03AtanDown ^ 2)) * q11EdgeS001G003082P03AtanH6)) = q11EdgeS001G003082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082P03AtanDown ^ 2) 5 0 q11EdgeS001G003082P03AtanH6 q11EdgeS001G003082P03AtanH5 q11EdgeS001G003082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_41618ddf1cd0c0ba : q11EdgeS001G003082P03AtanH4 = N3.frac (13278135041908112295334367) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G003082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P03AtanH4_exact : hsum (-q11EdgeS001G003082P03AtanDown ^ 2) 4 2 = q11EdgeS001G003082P03AtanH4 := by
  have hBridge1 : q11EdgeS001G003082P03AtanDown = N3.frac (47198133029) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47198133029 : Int) * (47198133029 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2227663761423180714841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G003082P03AtanDown * q11EdgeS001G003082P03AtanDown) = N3.frac (2227663761423180714841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P03AtanDown ^ 2) = (q11EdgeS001G003082P03AtanDown * q11EdgeS001G003082P03AtanDown) := pow_two q11EdgeS001G003082P03AtanDown
  have hBridge8 : (q11EdgeS001G003082P03AtanDown ^ 2) = N3.frac (2227663761423180714841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082P03AtanDown ^ 2)) = N3.frac (-2227663761423180714841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2227663761423180714841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082P03AtanH4 = N3.frac (13278135041908112295334367) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_41618ddf1cd0c0ba
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2227663761423180714841 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2227663761423180714841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G003082P03AtanDown ^ 2)) * q11EdgeS001G003082P03AtanH5) = N3.frac (-2227663761423180714841) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2227663761423180714841 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13278135041908112295334367 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G003082P03AtanDown ^ 2)) * q11EdgeS001G003082P03AtanH5)) = N3.frac (13278135041908112295334367) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13278135041908112295334367 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13278135041908112295334367 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G003082P03AtanDown ^ 2)) * q11EdgeS001G003082P03AtanH5)) = q11EdgeS001G003082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082P03AtanDown ^ 2) 4 1 q11EdgeS001G003082P03AtanH5 q11EdgeS001G003082P03AtanH4 q11EdgeS001G003082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_003431930a6a0412 : q11EdgeS001G003082P03AtanH3 = N3.frac (144481607553994395121047624102529163445784102070095) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G003082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P03AtanH3_exact : hsum (-q11EdgeS001G003082P03AtanDown ^ 2) 3 3 = q11EdgeS001G003082P03AtanH3 := by
  have hBridge1 : q11EdgeS001G003082P03AtanDown = N3.frac (47198133029) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47198133029 : Int) * (47198133029 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2227663761423180714841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G003082P03AtanDown * q11EdgeS001G003082P03AtanDown) = N3.frac (2227663761423180714841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P03AtanDown ^ 2) = (q11EdgeS001G003082P03AtanDown * q11EdgeS001G003082P03AtanDown) := pow_two q11EdgeS001G003082P03AtanDown
  have hBridge8 : (q11EdgeS001G003082P03AtanDown ^ 2) = N3.frac (2227663761423180714841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082P03AtanDown ^ 2)) = N3.frac (-2227663761423180714841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2227663761423180714841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082P03AtanH3 = N3.frac (144481607553994395121047624102529163445784102070095) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_003431930a6a0412
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082P03AtanH4 = N3.frac (13278135041908112295334367) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_41618ddf1cd0c0ba
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2227663761423180714841 : Int) * (13278135041908112295334367 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-29579220252141968731024905197550785736174240647 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G003082P03AtanDown ^ 2)) * q11EdgeS001G003082P03AtanH4) = N3.frac (-29579220252141968731024905197550785736174240647) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-29579220252141968731024905197550785736174240647 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144481607553994395121047624102529163445784102070095 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G003082P03AtanDown ^ 2)) * q11EdgeS001G003082P03AtanH4)) = N3.frac (144481607553994395121047624102529163445784102070095) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144481607553994395121047624102529163445784102070095 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144481607553994395121047624102529163445784102070095 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G003082P03AtanDown ^ 2)) * q11EdgeS001G003082P03AtanH4)) = q11EdgeS001G003082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082P03AtanDown ^ 2) 3 2 q11EdgeS001G003082P03AtanH4 q11EdgeS001G003082P03AtanH3 q11EdgeS001G003082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_764bee5b246337cc : q11EdgeS001G003082P03AtanH2 = N3.frac (1222815733684719345427353422143839597957714680110431376196327741945841605293) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G003082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P03AtanH2_exact : hsum (-q11EdgeS001G003082P03AtanDown ^ 2) 2 4 = q11EdgeS001G003082P03AtanH2 := by
  have hBridge1 : q11EdgeS001G003082P03AtanDown = N3.frac (47198133029) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47198133029 : Int) * (47198133029 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2227663761423180714841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G003082P03AtanDown * q11EdgeS001G003082P03AtanDown) = N3.frac (2227663761423180714841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P03AtanDown ^ 2) = (q11EdgeS001G003082P03AtanDown * q11EdgeS001G003082P03AtanDown) := pow_two q11EdgeS001G003082P03AtanDown
  have hBridge8 : (q11EdgeS001G003082P03AtanDown ^ 2) = N3.frac (2227663761423180714841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082P03AtanDown ^ 2)) = N3.frac (-2227663761423180714841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2227663761423180714841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082P03AtanH2 = N3.frac (1222815733684719345427353422143839597957714680110431376196327741945841605293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_764bee5b246337cc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082P03AtanH3 = N3.frac (144481607553994395121047624102529163445784102070095) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_003431930a6a0412
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2227663761423180714841 : Int) * (144481607553994395121047624102529163445784102070095 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-321856441340198994774349174200586702146332084874512356389071109988779895 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G003082P03AtanDown ^ 2)) * q11EdgeS001G003082P03AtanH3) = N3.frac (-321856441340198994774349174200586702146332084874512356389071109988779895) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-321856441340198994774349174200586702146332084874512356389071109988779895 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222815733684719345427353422143839597957714680110431376196327741945841605293 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G003082P03AtanDown ^ 2)) * q11EdgeS001G003082P03AtanH3)) = N3.frac (1222815733684719345427353422143839597957714680110431376196327741945841605293) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222815733684719345427353422143839597957714680110431376196327741945841605293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222815733684719345427353422143839597957714680110431376196327741945841605293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G003082P03AtanDown ^ 2)) * q11EdgeS001G003082P03AtanH3)) = q11EdgeS001G003082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082P03AtanDown ^ 2) 2 3 q11EdgeS001G003082P03AtanH3 q11EdgeS001G003082P03AtanH2 q11EdgeS001G003082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2c8baaaf4c170cd9 : q11EdgeS001G003082P03AtanH1 = N3.frac (2464341004191823596844686392933667116938538935038886046091983287708052434942486792758712959702491867) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G003082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P03AtanH1_exact : hsum (-q11EdgeS001G003082P03AtanDown ^ 2) 1 5 = q11EdgeS001G003082P03AtanH1 := by
  have hBridge1 : q11EdgeS001G003082P03AtanDown = N3.frac (47198133029) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47198133029 : Int) * (47198133029 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2227663761423180714841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G003082P03AtanDown * q11EdgeS001G003082P03AtanDown) = N3.frac (2227663761423180714841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P03AtanDown ^ 2) = (q11EdgeS001G003082P03AtanDown * q11EdgeS001G003082P03AtanDown) := pow_two q11EdgeS001G003082P03AtanDown
  have hBridge8 : (q11EdgeS001G003082P03AtanDown ^ 2) = N3.frac (2227663761423180714841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082P03AtanDown ^ 2)) = N3.frac (-2227663761423180714841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2227663761423180714841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082P03AtanH1 = N3.frac (2464341004191823596844686392933667116938538935038886046091983287708052434942486792758712959702491867) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2c8baaaf4c170cd9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082P03AtanH2 = N3.frac (1222815733684719345427353422143839597957714680110431376196327741945841605293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_764bee5b246337cc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2227663761423180714841 : Int) * (1222815733684719345427353422143839597957714680110431376196327741945841605293 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-2724022296827548321563677692165575427584788283047903196849769326611348334153042517808250709253413 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G003082P03AtanDown ^ 2)) * q11EdgeS001G003082P03AtanH2) = N3.frac (-2724022296827548321563677692165575427584788283047903196849769326611348334153042517808250709253413) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-2724022296827548321563677692165575427584788283047903196849769326611348334153042517808250709253413 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2464341004191823596844686392933667116938538935038886046091983287708052434942486792758712959702491867 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G003082P03AtanDown ^ 2)) * q11EdgeS001G003082P03AtanH2)) = N3.frac (2464341004191823596844686392933667116938538935038886046091983287708052434942486792758712959702491867) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2464341004191823596844686392933667116938538935038886046091983287708052434942486792758712959702491867 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2464341004191823596844686392933667116938538935038886046091983287708052434942486792758712959702491867 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G003082P03AtanDown ^ 2)) * q11EdgeS001G003082P03AtanH2)) = q11EdgeS001G003082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082P03AtanDown ^ 2) 1 4 q11EdgeS001G003082P03AtanH2 q11EdgeS001G003082P03AtanH1 q11EdgeS001G003082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_57767edd5e4a5922 : q11EdgeS001G003082P03AtanH0 = N3.frac (8942006104420310927050798465480287901659375104641744225941555116911581599569013832446340574830665457879173327763604015849693) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G003082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P03AtanH0_exact : hsum (-q11EdgeS001G003082P03AtanDown ^ 2) 0 6 = q11EdgeS001G003082P03AtanH0 := by
  have hBridge1 : q11EdgeS001G003082P03AtanDown = N3.frac (47198133029) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47198133029 : Int) * (47198133029 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2227663761423180714841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G003082P03AtanDown * q11EdgeS001G003082P03AtanDown) = N3.frac (2227663761423180714841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P03AtanDown ^ 2) = (q11EdgeS001G003082P03AtanDown * q11EdgeS001G003082P03AtanDown) := pow_two q11EdgeS001G003082P03AtanDown
  have hBridge8 : (q11EdgeS001G003082P03AtanDown ^ 2) = N3.frac (2227663761423180714841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082P03AtanDown ^ 2)) = N3.frac (-2227663761423180714841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2227663761423180714841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082P03AtanH0 = N3.frac (8942006104420310927050798465480287901659375104641744225941555116911581599569013832446340574830665457879173327763604015849693) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_57767edd5e4a5922
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082P03AtanH1 = N3.frac (2464341004191823596844686392933667116938538935038886046091983287708052434942486792758712959702491867) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2c8baaaf4c170cd9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2227663761423180714841 : Int) * (2464341004191823596844686392933667116938538935038886046091983287708052434942486792758712959702491867 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-5489723150827336106961465510148242893055467511515246016679553501762410719340906945380574285012128046231163121966048698147 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G003082P03AtanDown ^ 2)) * q11EdgeS001G003082P03AtanH1) = N3.frac (-5489723150827336106961465510148242893055467511515246016679553501762410719340906945380574285012128046231163121966048698147) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-5489723150827336106961465510148242893055467511515246016679553501762410719340906945380574285012128046231163121966048698147 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8942006104420310927050798465480287901659375104641744225941555116911581599569013832446340574830665457879173327763604015849693 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G003082P03AtanDown ^ 2)) * q11EdgeS001G003082P03AtanH1)) = N3.frac (8942006104420310927050798465480287901659375104641744225941555116911581599569013832446340574830665457879173327763604015849693) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8942006104420310927050798465480287901659375104641744225941555116911581599569013832446340574830665457879173327763604015849693 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8942006104420310927050798465480287901659375104641744225941555116911581599569013832446340574830665457879173327763604015849693 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G003082P03AtanDown ^ 2)) * q11EdgeS001G003082P03AtanH1)) = q11EdgeS001G003082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082P03AtanDown ^ 2) 0 5 q11EdgeS001G003082P03AtanH1 q11EdgeS001G003082P03AtanH0 q11EdgeS001G003082P03AtanH1_exact hBridge33
theorem q11EdgeS001G003082P03AtanP0_exact : (q11EdgeS001G003082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G003082P03AtanP0 := by
  have hBridge1 : q11EdgeS001G003082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G003082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_09d4f034b104cd16 : q11EdgeS001G003082P03AtanP1 = N3.frac (2227663761423180714841) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G003082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P03AtanP1_exact : (q11EdgeS001G003082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G003082P03AtanP1 := by
  have hBridge1 : q11EdgeS001G003082P03AtanP1 = N3.frac (2227663761423180714841) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_09d4f034b104cd16
  have hBridge2 : q11EdgeS001G003082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G003082P03AtanDown = N3.frac (47198133029) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47198133029 : Int) * (47198133029 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2227663761423180714841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G003082P03AtanDown * q11EdgeS001G003082P03AtanDown) = N3.frac (2227663761423180714841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P03AtanDown ^ 2) = (q11EdgeS001G003082P03AtanDown * q11EdgeS001G003082P03AtanDown) := pow_two q11EdgeS001G003082P03AtanDown
  have hBridge10 : (q11EdgeS001G003082P03AtanDown ^ 2) = N3.frac (2227663761423180714841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2227663761423180714841 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2227663761423180714841 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082P03AtanP0 * (q11EdgeS001G003082P03AtanDown ^ 2)) = N3.frac (2227663761423180714841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2227663761423180714841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2227663761423180714841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082P03AtanP0 * (q11EdgeS001G003082P03AtanDown ^ 2)) = q11EdgeS001G003082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P03AtanDown ^ 2) 0 q11EdgeS001G003082P03AtanP0 q11EdgeS001G003082P03AtanP1 q11EdgeS001G003082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_099113c6db742bce : q11EdgeS001G003082P03AtanP2 = N3.frac (4962485833958073806789823071415339757655281) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G003082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P03AtanP2_exact : (q11EdgeS001G003082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G003082P03AtanP2 := by
  have hBridge1 : q11EdgeS001G003082P03AtanP2 = N3.frac (4962485833958073806789823071415339757655281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_099113c6db742bce
  have hBridge2 : q11EdgeS001G003082P03AtanP1 = N3.frac (2227663761423180714841) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_09d4f034b104cd16
  have hBridge3 : q11EdgeS001G003082P03AtanDown = N3.frac (47198133029) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47198133029 : Int) * (47198133029 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2227663761423180714841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G003082P03AtanDown * q11EdgeS001G003082P03AtanDown) = N3.frac (2227663761423180714841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P03AtanDown ^ 2) = (q11EdgeS001G003082P03AtanDown * q11EdgeS001G003082P03AtanDown) := pow_two q11EdgeS001G003082P03AtanDown
  have hBridge10 : (q11EdgeS001G003082P03AtanDown ^ 2) = N3.frac (2227663761423180714841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2227663761423180714841 : Int) * (2227663761423180714841 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (4962485833958073806789823071415339757655281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082P03AtanP1 * (q11EdgeS001G003082P03AtanDown ^ 2)) = N3.frac (4962485833958073806789823071415339757655281) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4962485833958073806789823071415339757655281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (4962485833958073806789823071415339757655281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082P03AtanP1 * (q11EdgeS001G003082P03AtanDown ^ 2)) = q11EdgeS001G003082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P03AtanDown ^ 2) 1 q11EdgeS001G003082P03AtanP1 q11EdgeS001G003082P03AtanP2 q11EdgeS001G003082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ab17abc56a5175f7 : q11EdgeS001G003082P03AtanP3 = N3.frac (11054749858884292515351718305774422804436649486229290515638725321) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G003082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P03AtanP3_exact : (q11EdgeS001G003082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G003082P03AtanP3 := by
  have hBridge1 : q11EdgeS001G003082P03AtanP3 = N3.frac (11054749858884292515351718305774422804436649486229290515638725321) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ab17abc56a5175f7
  have hBridge2 : q11EdgeS001G003082P03AtanP2 = N3.frac (4962485833958073806789823071415339757655281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_099113c6db742bce
  have hBridge3 : q11EdgeS001G003082P03AtanDown = N3.frac (47198133029) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47198133029 : Int) * (47198133029 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2227663761423180714841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G003082P03AtanDown * q11EdgeS001G003082P03AtanDown) = N3.frac (2227663761423180714841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P03AtanDown ^ 2) = (q11EdgeS001G003082P03AtanDown * q11EdgeS001G003082P03AtanDown) := pow_two q11EdgeS001G003082P03AtanDown
  have hBridge10 : (q11EdgeS001G003082P03AtanDown ^ 2) = N3.frac (2227663761423180714841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4962485833958073806789823071415339757655281 : Int) * (2227663761423180714841 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (11054749858884292515351718305774422804436649486229290515638725321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082P03AtanP2 * (q11EdgeS001G003082P03AtanDown ^ 2)) = N3.frac (11054749858884292515351718305774422804436649486229290515638725321) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11054749858884292515351718305774422804436649486229290515638725321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (11054749858884292515351718305774422804436649486229290515638725321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082P03AtanP2 * (q11EdgeS001G003082P03AtanDown ^ 2)) = q11EdgeS001G003082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P03AtanDown ^ 2) 2 q11EdgeS001G003082P03AtanP2 q11EdgeS001G003082P03AtanP3 q11EdgeS001G003082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_08cb0e416af1b66f : q11EdgeS001G003082P03AtanP4 = N3.frac (24626265652234559276243657820207084841310799741207932294310858711865049552042827188961) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G003082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P03AtanP4_exact : (q11EdgeS001G003082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G003082P03AtanP4 := by
  have hBridge1 : q11EdgeS001G003082P03AtanP4 = N3.frac (24626265652234559276243657820207084841310799741207932294310858711865049552042827188961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_08cb0e416af1b66f
  have hBridge2 : q11EdgeS001G003082P03AtanP3 = N3.frac (11054749858884292515351718305774422804436649486229290515638725321) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ab17abc56a5175f7
  have hBridge3 : q11EdgeS001G003082P03AtanDown = N3.frac (47198133029) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47198133029 : Int) * (47198133029 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2227663761423180714841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G003082P03AtanDown * q11EdgeS001G003082P03AtanDown) = N3.frac (2227663761423180714841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P03AtanDown ^ 2) = (q11EdgeS001G003082P03AtanDown * q11EdgeS001G003082P03AtanDown) := pow_two q11EdgeS001G003082P03AtanDown
  have hBridge10 : (q11EdgeS001G003082P03AtanDown ^ 2) = N3.frac (2227663761423180714841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11054749858884292515351718305774422804436649486229290515638725321 : Int) * (2227663761423180714841 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (24626265652234559276243657820207084841310799741207932294310858711865049552042827188961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082P03AtanP3 * (q11EdgeS001G003082P03AtanDown ^ 2)) = N3.frac (24626265652234559276243657820207084841310799741207932294310858711865049552042827188961) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24626265652234559276243657820207084841310799741207932294310858711865049552042827188961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (24626265652234559276243657820207084841310799741207932294310858711865049552042827188961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082P03AtanP3 * (q11EdgeS001G003082P03AtanDown ^ 2)) = q11EdgeS001G003082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P03AtanDown ^ 2) 3 q11EdgeS001G003082P03AtanP3 q11EdgeS001G003082P03AtanP4 q11EdgeS001G003082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ab7c825cee88833c : q11EdgeS001G003082P03AtanP5 = N3.frac (54859039572663317074071370635684955122088338339215728419715657014338909996710693766591289383992146564070201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G003082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P03AtanP5_exact : (q11EdgeS001G003082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G003082P03AtanP5 := by
  have hBridge1 : q11EdgeS001G003082P03AtanP5 = N3.frac (54859039572663317074071370635684955122088338339215728419715657014338909996710693766591289383992146564070201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ab7c825cee88833c
  have hBridge2 : q11EdgeS001G003082P03AtanP4 = N3.frac (24626265652234559276243657820207084841310799741207932294310858711865049552042827188961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_08cb0e416af1b66f
  have hBridge3 : q11EdgeS001G003082P03AtanDown = N3.frac (47198133029) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47198133029 : Int) * (47198133029 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2227663761423180714841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G003082P03AtanDown * q11EdgeS001G003082P03AtanDown) = N3.frac (2227663761423180714841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P03AtanDown ^ 2) = (q11EdgeS001G003082P03AtanDown * q11EdgeS001G003082P03AtanDown) := pow_two q11EdgeS001G003082P03AtanDown
  have hBridge10 : (q11EdgeS001G003082P03AtanDown ^ 2) = N3.frac (2227663761423180714841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24626265652234559276243657820207084841310799741207932294310858711865049552042827188961 : Int) * (2227663761423180714841 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (54859039572663317074071370635684955122088338339215728419715657014338909996710693766591289383992146564070201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082P03AtanP4 * (q11EdgeS001G003082P03AtanDown ^ 2)) = N3.frac (54859039572663317074071370635684955122088338339215728419715657014338909996710693766591289383992146564070201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (54859039572663317074071370635684955122088338339215728419715657014338909996710693766591289383992146564070201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (54859039572663317074071370635684955122088338339215728419715657014338909996710693766591289383992146564070201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082P03AtanP4 * (q11EdgeS001G003082P03AtanDown ^ 2)) = q11EdgeS001G003082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P03AtanDown ^ 2) 4 q11EdgeS001G003082P03AtanP4 q11EdgeS001G003082P03AtanP5 q11EdgeS001G003082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a30485bde9746877 : q11EdgeS001G003082P03AtanP6 = N3.frac (122207494442502285281811714774338671110249337851212150808957545751114038185200957424452800205798463054781542552999230665686553041) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G003082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P03AtanP6_exact : (q11EdgeS001G003082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G003082P03AtanP6 := by
  have hBridge1 : q11EdgeS001G003082P03AtanP6 = N3.frac (122207494442502285281811714774338671110249337851212150808957545751114038185200957424452800205798463054781542552999230665686553041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a30485bde9746877
  have hBridge2 : q11EdgeS001G003082P03AtanP5 = N3.frac (54859039572663317074071370635684955122088338339215728419715657014338909996710693766591289383992146564070201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ab7c825cee88833c
  have hBridge3 : q11EdgeS001G003082P03AtanDown = N3.frac (47198133029) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47198133029 : Int) * (47198133029 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2227663761423180714841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G003082P03AtanDown * q11EdgeS001G003082P03AtanDown) = N3.frac (2227663761423180714841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P03AtanDown ^ 2) = (q11EdgeS001G003082P03AtanDown * q11EdgeS001G003082P03AtanDown) := pow_two q11EdgeS001G003082P03AtanDown
  have hBridge10 : (q11EdgeS001G003082P03AtanDown ^ 2) = N3.frac (2227663761423180714841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (54859039572663317074071370635684955122088338339215728419715657014338909996710693766591289383992146564070201 : Int) * (2227663761423180714841 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (122207494442502285281811714774338671110249337851212150808957545751114038185200957424452800205798463054781542552999230665686553041 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082P03AtanP5 * (q11EdgeS001G003082P03AtanDown ^ 2)) = N3.frac (122207494442502285281811714774338671110249337851212150808957545751114038185200957424452800205798463054781542552999230665686553041) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (122207494442502285281811714774338671110249337851212150808957545751114038185200957424452800205798463054781542552999230665686553041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (122207494442502285281811714774338671110249337851212150808957545751114038185200957424452800205798463054781542552999230665686553041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082P03AtanP5 * (q11EdgeS001G003082P03AtanDown ^ 2)) = q11EdgeS001G003082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P03AtanDown ^ 2) 5 q11EdgeS001G003082P03AtanP5 q11EdgeS001G003082P03AtanP6 q11EdgeS001G003082P03AtanP5_exact hBridge19
def q11EdgeS001G003082P03AtanSeries : QI := ⟨((6632889884446550608747490589042779260373663720314455561507980172767015849114043517708361478825713759897744072341205571067243556630693387397747414725050421798051 : Rat) / (45045 * 2 ^ 520)), ((6632889884587169812168475927382710600496181308142301474749471494953951966642318677262326128740521604699434245980802619593221570414472906685770936932558926715741 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G003082P03AtanShifted : QI := ⟨((6632889884446550608747490589042779260373663720314455561507980172767015849114043517708361478825713759897744072341205571067243556630693387397747414725050421798051 : Rat) / (45045 * 2 ^ 520)), ((6632889884587169812168475927382710600496181308142301474749471494953951966642318677262326128740521604699434245980802619593221570414472906685770936932558926715741 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G003082P03AtanPositive : QI := ⟨((4505762261162467393422410575713027380432819139764261946656950395865949823074750109168908877819310172844419520358933361886020346219722128106121473524664354514813374174700686807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4505762261165149491891077555785838309285871601227511139980490999597569163932135919560363510228504668750702744868622408738100859118173983907011994041653616055589312070684062249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G003082P03AtanValue : QI := ⟨((1679939651495 : Rat) / 1099511627776), ((1679939651497 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_2086cb7b114dab62 : q11EdgeS001G003082P03AtanSeries.lo = N3.frac (6632889884446550608747490589042779260373663720314455561507980172767015849114043517708361478825713759897744072341205571067243556630693387397747414725050421798051) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G003082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_61964a9dde309119 : q11EdgeS001G003082P03AtanSeries.hi = N3.frac (6632889884587169812168475927382710600496181308142301474749471494953951966642318677262326128740521604699434245980802619593221570414472906685770936932558926715741) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G003082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P03AtanSeries_exact : atser q11EdgeS001G003082P03AtanRatio = q11EdgeS001G003082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G003082P03AtanRatio q11EdgeS001G003082P03AtanDown q11EdgeS001G003082P03AtanUp q11EdgeS001G003082P03AtanH0 q11EdgeS001G003082P03AtanP6 q11EdgeS001G003082P03AtanSeries
    q11EdgeS001G003082P03AtanDown_exact q11EdgeS001G003082P03AtanUp_exact q11EdgeS001G003082P03AtanH0_exact q11EdgeS001G003082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082P03AtanDown = N3.frac (47198133029) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G003082P03AtanUp = N3.frac (23599066515) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G003082P03AtanH0 = N3.frac (8942006104420310927050798465480287901659375104641744225941555116911581599569013832446340574830665457879173327763604015849693) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_57767edd5e4a5922
  have hBridge7 : q11EdgeS001G003082P03AtanP6 = N3.frac (122207494442502285281811714774338671110249337851212150808957545751114038185200957424452800205798463054781542552999230665686553041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a30485bde9746877
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (47198133029 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47198133029 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G003082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (47198133029 : Int) * (8942006104420310927050798465480287901659375104641744225941555116911581599569013832446340574830665457879173327763604015849693 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (422045993662559900064485900614407692759738456033891839362582151187128475967246923930143498955098077429576418932335201404552434682810097 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G003082P03AtanDown * q11EdgeS001G003082P03AtanH0) = N3.frac (422045993662559900064485900614407692759738456033891839362582151187128475967246923930143498955098077429576418932335201404552434682810097) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (47198133029 : Int) * (122207494442502285281811714774338671110249337851212150808957545751114038185200957424452800205798463054781542552999230665686553041 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (5767965579838001052367458068049841314560627373260676102782388209174434099214500527617488481644834436423320959950281971893730156045582491189 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G003082P03AtanDown * q11EdgeS001G003082P03AtanP6) = N3.frac (5767965579838001052367458068049841314560627373260676102782388209174434099214500527617488481644834436423320959950281971893730156045582491189) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (5767965579838001052367458068049841314560627373260676102782388209174434099214500527617488481644834436423320959950281971893730156045582491189 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (5767965579838001052367458068049841314560627373260676102782388209174434099214500527617488481644834436423320959950281971893730156045582491189 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G003082P03AtanDown * q11EdgeS001G003082P03AtanP6) / (13 : Rat)) = N3.frac (5767965579838001052367458068049841314560627373260676102782388209174434099214500527617488481644834436423320959950281971893730156045582491189) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((422045993662559900064485900614407692759738456033891839362582151187128475967246923930143498955098077429576418932335201404552434682810097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (5767965579838001052367458068049841314560627373260676102782388209174434099214500527617488481644834436423320959950281971893730156045582491189 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6632889884446550608747490589042779260373663720314455561507980172767015849114043517708361478825713759897744072341205571067243556630693387397747414725050421798051 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G003082P03AtanDown * q11EdgeS001G003082P03AtanH0) - ((q11EdgeS001G003082P03AtanDown * q11EdgeS001G003082P03AtanP6) / (13 : Rat))) = N3.frac (6632889884446550608747490589042779260373663720314455561507980172767015849114043517708361478825713759897744072341205571067243556630693387397747414725050421798051) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((422045993662559900064485900614407692759738456033891839362582151187128475967246923930143498955098077429576418932335201404552434682810097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (5767965579838001052367458068049841314560627373260676102782388209174434099214500527617488481644834436423320959950281971893730156045582491189 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6632889884446550648719492057320126553280148131899855871413127869463501241395993807287189786382202416286939250139908215480857809086147452621297396120937085737821 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G003082P03AtanDown * q11EdgeS001G003082P03AtanH0) + ((q11EdgeS001G003082P03AtanDown * q11EdgeS001G003082P03AtanP6) / (13 : Rat))) = N3.frac (6632889884446550648719492057320126553280148131899855871413127869463501241395993807287189786382202416286939250139908215480857809086147452621297396120937085737821) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((23599066515 : Int) * 1099511627776 - (47198133029 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G003082P03AtanUp - q11EdgeS001G003082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((6632889884446550648719492057320126553280148131899855871413127869463501241395993807287189786382202416286939250139908215480857809086147452621297396120937085737821 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6632889884587169812168475927382710600496181308142301474749471494953951966642318677262326128740521604699434245980802619593221570414472906685770936932558926715741 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G003082P03AtanDown * q11EdgeS001G003082P03AtanH0) + ((q11EdgeS001G003082P03AtanDown * q11EdgeS001G003082P03AtanP6) / (13 : Rat))) + (q11EdgeS001G003082P03AtanUp - q11EdgeS001G003082P03AtanDown)) = N3.frac (6632889884587169812168475927382710600496181308142301474749471494953951966642318677262326128740521604699434245980802619593221570414472906685770936932558926715741) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G003082P03AtanSeries.lo = N3.frac (6632889884446550608747490589042779260373663720314455561507980172767015849114043517708361478825713759897744072341205571067243556630693387397747414725050421798051) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2086cb7b114dab62
  have hBridge52 : q11EdgeS001G003082P03AtanSeries.hi = N3.frac (6632889884587169812168475927382710600496181308142301474749471494953951966642318677262326128740521604699434245980802619593221570414472906685770936932558926715741) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_61964a9dde309119
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (6632889884446550608747490589042779260373663720314455561507980172767015849114043517708361478825713759897744072341205571067243556630693387397747414725050421798051 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6632889884446550608747490589042779260373663720314455561507980172767015849114043517708361478825713759897744072341205571067243556630693387397747414725050421798051 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G003082P03AtanDown * q11EdgeS001G003082P03AtanH0) - ((q11EdgeS001G003082P03AtanDown * q11EdgeS001G003082P03AtanP6) / (13 : Rat))) = q11EdgeS001G003082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (6632889884587169812168475927382710600496181308142301474749471494953951966642318677262326128740521604699434245980802619593221570414472906685770936932558926715741 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6632889884587169812168475927382710600496181308142301474749471494953951966642318677262326128740521604699434245980802619593221570414472906685770936932558926715741 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G003082P03AtanDown * q11EdgeS001G003082P03AtanH0) + ((q11EdgeS001G003082P03AtanDown * q11EdgeS001G003082P03AtanP6) / (13 : Rat))) + (q11EdgeS001G003082P03AtanUp - q11EdgeS001G003082P03AtanDown)) = q11EdgeS001G003082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_59c86fba41ef2dce : q11EdgeS001G003082P03AtanShifted.lo = N3.frac (6632889884446550608747490589042779260373663720314455561507980172767015849114043517708361478825713759897744072341205571067243556630693387397747414725050421798051) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G003082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_605b082170d6d9ab : q11EdgeS001G003082P03AtanShifted.hi = N3.frac (6632889884587169812168475927382710600496181308142301474749471494953951966642318677262326128740521604699434245980802619593221570414472906685770936932558926715741) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G003082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P03AtanShifted_exact : atanS q11EdgeS001G003082P03AtanReduced = q11EdgeS001G003082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G003082P03AtanReduced q11EdgeS001G003082P03AtanRatio q11EdgeS001G003082P03AtanIndex q11EdgeS001G003082P03AtanSeries q11EdgeS001G003082P03AtanShifted
    q11EdgeS001G003082P03AtanIndex_exact q11EdgeS001G003082P03AtanRatio_exact q11EdgeS001G003082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082P03AtanSeries.lo = N3.frac (6632889884446550608747490589042779260373663720314455561507980172767015849114043517708361478825713759897744072341205571067243556630693387397747414725050421798051) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2086cb7b114dab62
  have hBridge5 : q11EdgeS001G003082P03AtanSeries.hi = N3.frac (6632889884587169812168475927382710600496181308142301474749471494953951966642318677262326128740521604699434245980802619593221570414472906685770936932558926715741) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_61964a9dde309119
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (6632889884446550608747490589042779260373663720314455561507980172767015849114043517708361478825713759897744072341205571067243556630693387397747414725050421798051 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6632889884446550608747490589042779260373663720314455561507980172767015849114043517708361478825713759897744072341205571067243556630693387397747414725050421798051 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G003082P03AtanSeries.lo) = N3.frac (6632889884446550608747490589042779260373663720314455561507980172767015849114043517708361478825713759897744072341205571067243556630693387397747414725050421798051) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (6632889884587169812168475927382710600496181308142301474749471494953951966642318677262326128740521604699434245980802619593221570414472906685770936932558926715741 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6632889884587169812168475927382710600496181308142301474749471494953951966642318677262326128740521604699434245980802619593221570414472906685770936932558926715741 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G003082P03AtanSeries.hi) = N3.frac (6632889884587169812168475927382710600496181308142301474749471494953951966642318677262326128740521604699434245980802619593221570414472906685770936932558926715741) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G003082P03AtanShifted.lo = N3.frac (6632889884446550608747490589042779260373663720314455561507980172767015849114043517708361478825713759897744072341205571067243556630693387397747414725050421798051) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_59c86fba41ef2dce
  have hBridge17 : q11EdgeS001G003082P03AtanShifted.hi = N3.frac (6632889884587169812168475927382710600496181308142301474749471494953951966642318677262326128740521604699434245980802619593221570414472906685770936932558926715741) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_605b082170d6d9ab
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (6632889884446550608747490589042779260373663720314455561507980172767015849114043517708361478825713759897744072341205571067243556630693387397747414725050421798051 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6632889884446550608747490589042779260373663720314455561507980172767015849114043517708361478825713759897744072341205571067243556630693387397747414725050421798051 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G003082P03AtanSeries.lo) = q11EdgeS001G003082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (6632889884587169812168475927382710600496181308142301474749471494953951966642318677262326128740521604699434245980802619593221570414472906685770936932558926715741 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6632889884587169812168475927382710600496181308142301474749471494953951966642318677262326128740521604699434245980802619593221570414472906685770936932558926715741 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G003082P03AtanSeries.hi) = q11EdgeS001G003082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G003082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e7e9a9499eafd29e : q11EdgeS001G003082P03AtanPositive.lo = N3.frac (4505762261162467393422410575713027380432819139764261946656950395865949823074750109168908877819310172844419520358933361886020346219722128106121473524664354514813374174700686807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G003082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4217a455491e26f2 : q11EdgeS001G003082P03AtanPositive.hi = N3.frac (4505762261165149491891077555785838309285871601227511139980490999597569163932135919560363510228504668750702744868622408738100859118173983907011994041653616055589312070684062249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G003082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P03AtanPositive_exact : atanP q11EdgeS001G003082P03AtanMagnitude = q11EdgeS001G003082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G003082P03AtanMagnitude q11EdgeS001G003082P03AtanReduced q11EdgeS001G003082P03AtanShifted q11EdgeS001G003082P03AtanPositive
    q11EdgeS001G003082P03AtanReduced_exact q11EdgeS001G003082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082P03AtanMagnitude = N3.frac (139104409064434111359) (5971258728125000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5971258728125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5971258728124999999 rfl
  have hInt7 : (1 : Int) * 5971258728125000000 < (139104409064434111359 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 133133150336309111358 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G003082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G003082P03AtanShifted.lo = N3.frac (6632889884446550608747490589042779260373663720314455561507980172767015849114043517708361478825713759897744072341205571067243556630693387397747414725050421798051) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_59c86fba41ef2dce
  have hBridge24 : q11EdgeS001G003082P03AtanShifted.hi = N3.frac (6632889884587169812168475927382710600496181308142301474749471494953951966642318677262326128740521604699434245980802619593221570414472906685770936932558926715741) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_605b082170d6d9ab
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (6632889884587169812168475927382710600496181308142301474749471494953951966642318677262326128740521604699434245980802619593221570414472906685770936932558926715741 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4505762261162467393422410575713027380432819139764261946656950395865949823074750109168908877819310172844419520358933361886020346219722128106121473524664354514813374174700686807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G003082P03AtanShifted.hi) = N3.frac (4505762261162467393422410575713027380432819139764261946656950395865949823074750109168908877819310172844419520358933361886020346219722128106121473524664354514813374174700686807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (6632889884446550608747490589042779260373663720314455561507980172767015849114043517708361478825713759897744072341205571067243556630693387397747414725050421798051 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4505762261165149491891077555785838309285871601227511139980490999597569163932135919560363510228504668750702744868622408738100859118173983907011994041653616055589312070684062249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G003082P03AtanShifted.lo) = N3.frac (4505762261165149491891077555785838309285871601227511139980490999597569163932135919560363510228504668750702744868622408738100859118173983907011994041653616055589312070684062249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G003082P03AtanPositive.lo = N3.frac (4505762261162467393422410575713027380432819139764261946656950395865949823074750109168908877819310172844419520358933361886020346219722128106121473524664354514813374174700686807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e7e9a9499eafd29e
  have hBridge46 : q11EdgeS001G003082P03AtanPositive.hi = N3.frac (4505762261165149491891077555785838309285871601227511139980490999597569163932135919560363510228504668750702744868622408738100859118173983907011994041653616055589312070684062249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4217a455491e26f2
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4505762261162467393422410575713027380432819139764261946656950395865949823074750109168908877819310172844419520358933361886020346219722128106121473524664354514813374174700686807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4505762261162467393422410575713027380432819139764261946656950395865949823074750109168908877819310172844419520358933361886020346219722128106121473524664354514813374174700686807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G003082P03AtanShifted.hi) = q11EdgeS001G003082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4505762261165149491891077555785838309285871601227511139980490999597569163932135919560363510228504668750702744868622408738100859118173983907011994041653616055589312070684062249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4505762261165149491891077555785838309285871601227511139980490999597569163932135919560363510228504668750702744868622408738100859118173983907011994041653616055589312070684062249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G003082P03AtanShifted.lo) = q11EdgeS001G003082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G003082P03AtanValue_exact : atanI q11EdgeS001G003082P03AtanArgument = q11EdgeS001G003082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G003082P03AtanArgument q11EdgeS001G003082P03AtanMagnitude q11EdgeS001G003082P03AtanPositive q11EdgeS001G003082P03AtanValue
    q11EdgeS001G003082P03AtanMagnitude_exact q11EdgeS001G003082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082P03AtanArgument = N3.frac (139104409064434111359) (5971258728125000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5971258728125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5971258728124999999 rfl
  have hInt7 : (0 : Int) * 5971258728125000000 ≤ (139104409064434111359 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139104409064434111359 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G003082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G003082P03AtanPositive.lo = N3.frac (4505762261162467393422410575713027380432819139764261946656950395865949823074750109168908877819310172844419520358933361886020346219722128106121473524664354514813374174700686807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e7e9a9499eafd29e
  have hBridge10 : q11EdgeS001G003082P03AtanPositive.hi = N3.frac (4505762261165149491891077555785838309285871601227511139980490999597569163932135919560363510228504668750702744868622408738100859118173983907011994041653616055589312070684062249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4217a455491e26f2
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1679939651495 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4505762261162467393422410575713027380432819139764261946656950395865949823074750109168908877819310172844419520358933361886020346219722128106121473524664354514813374174700686807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 636812608427974411026869259216252976924821288812933944352911936763403479047648895407773683902210331102379603664294743905530771156585057147949573647314335680112748749737951232 rfl
  have hInt13 : (4505762261162467393422410575713027380432819139764261946656950395865949823074750109168908877819310172844419520358933361886020346219722128106121473524664354514813374174700686807 : Int) * 1099511627776 < ((1679939651495 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2312184990225659799668013338655731099307151530467263124492585256754403458133322411086564342274196724074854210066224124066673055265603093453794096857954502719887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G003082P03AtanPositive.lo) = N3.frac (1679939651495) 1099511627776 := root129_rdn_cert (1679939651495 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1679939651497 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4505762261165149491891077555785838309285871601227511139980490999597569163932135919560363510228504668750702744868622408738100859118173983907011994041653616055589312070684062249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 636813462913888393050486044446505510473479822617777504089976049754052397419856229602600360623039802655409177862749305119090706739561270548993922552790771385878453218101428223 rfl
  have hInt17 : (4505762261165149491891077555785838309285871601227511139980490999597569163932135919560363510228504668750702744868622408738100859118173983907011994041653616055589312070684062249 : Int) * 1099511627776 ≤ (1679939651497 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2312184135739745817644396553425478565758492996662419564755521143763754539761115076891737665553367252521824635867769562853113119682626880052749747952478067014121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G003082P03AtanPositive.hi) = N3.frac (1679939651497) 1099511627776 := root129_rup_cert (1679939651497 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G003082P03AtanValue.lo = N3.frac (1679939651495) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G003082P03AtanValue.hi = N3.frac (1679939651497) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1679939651495 : Int) * 1099511627776 = (1679939651495 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G003082P03AtanPositive.lo) = q11EdgeS001G003082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1679939651497 : Int) * 1099511627776 = (1679939651497 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G003082P03AtanPositive.hi) = q11EdgeS001G003082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G003082P03 : EV := ⟨⟨((-2732343149 : Rat) / 4294967296), ((-699479846139 : Rat) / 1099511627776)⟩, ⟨((634112337377 : Rat) / 1099511627776), ((1268224674759 : Rat) / 2199023255552)⟩, ⟨((1679939651495 : Rat) / 1099511627776), ((1679939651497 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G003082P03AtU_exact : edge q11EdgeS001G003082P03U q11EdgeS001G003082Y = q11EdgeS001G003082P03 := by
  refine q11Edge082_exact q11EdgeS001G003082P03U q11EdgeS001G003082Y q11EdgeS001G003082P03LogArgument q11EdgeS001G003082P03AtanArgument q11EdgeS001G003082P03LogValue q11EdgeS001G003082P03AtanValue q11EdgeS001G003082P03
    q11EdgeS001G003082P03LogArgument_exact q11EdgeS001G003082P03AtanArgument_exact q11EdgeS001G003082P03LogValue_exact q11EdgeS001G003082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082P03U = N3.frac (139104409064434111359) (78212030360637111250) := rfl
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
  have hInt17 : 0 < (78212030360637111250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78212030360637111249 rfl
  have hInt18 : (0 : Int) * 78212030360637111250 ≤ (139104409064434111359 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139104409064434111359 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G003082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62569624288509689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62569624288509688 rfl
  have hInt22 : (0 : Int) * 62569624288509689 ≤ (4777006982500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4777006982500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G003082P03LogValue.lo = N3.frac (634112337377) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G003082P03LogValue.hi = N3.frac (1268224674759) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (634112337377 : Int) * (1099511627776 : Int) = (634112337377 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P03LogValue.lo) = N3.frac (634112337377) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1268224674759 : Int) * (2199023255552 : Int) = (1268224674759 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P03LogValue.hi) = N3.frac (1268224674759) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G003082P03AtanValue.lo = N3.frac (1679939651495) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G003082P03AtanValue.hi = N3.frac (1679939651497) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((634112337377 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-465399290399 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P03LogValue.lo) - (1 : Rat)) = N3.frac (-465399290399) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78212030360637111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5058531577264120147465994240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (139104409064434111359 : Int) * (-465399290399 : Int) * (5058531577264120147465994240000 : Int) = (-3808181957056462287939337973073 : Int) * 78212030360637111250 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G003082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P03LogValue.lo) - (1 : Rat))) = N3.frac (-3808181957056462287939337973073) (5058531577264120147465994240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62569624288509689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2149875920337251062673047552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4777006982500000 : Int) * (1679939651495 : Int) * (2149875920337251062673047552 : Int) = (250783857667819736369921875 : Int) * 62569624288509689 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G003082Y * q11EdgeS001G003082P03AtanValue.lo) = N3.frac (250783857667819736369921875) (2149875920337251062673047552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5058531577264120147465994240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2149875920337251062673047552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (85995036813490042506921902080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3808181957056462287939337973073 : Int) * 2149875920337251062673047552 + (250783857667819736369921875 : Int) * 5058531577264120147465994240000) * (85995036813490042506921902080000 : Int) = (-54707738963247069440171870542241 : Int) * 5058531577264120147465994240000 * 2149875920337251062673047552 := rfl
  have hBridge57 : ((q11EdgeS001G003082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082P03AtanValue.lo)) = N3.frac (-54707738963247069440171870542241) (85995036813490042506921902080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1268224674759 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-930798580793 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P03LogValue.hi) - (1 : Rat)) = N3.frac (-930798580793) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78212030360637111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (171990073626980085013843804160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (139104409064434111359 : Int) * (-930798580793 : Int) * (171990073626980085013843804160000 : Int) = (-129478186539224195744615320527687 : Int) * 78212030360637111250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G003082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P03LogValue.hi) - (1 : Rat))) = N3.frac (-129478186539224195744615320527687) (171990073626980085013843804160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62569624288509689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2149875920337251062673047552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4777006982500000 : Int) * (1679939651497 : Int) * (2149875920337251062673047552 : Int) = (250783857668118299306328125 : Int) * 62569624288509689 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G003082Y * q11EdgeS001G003082P03AtanValue.hi) = N3.frac (250783857668118299306328125) (2149875920337251062673047552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (171990073626980085013843804160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2149875920337251062673047552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10117063154528240294931988480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-129478186539224195744615320527687 : Int) * 2149875920337251062673047552 + (250783857668118299306328125 : Int) * 171990073626980085013843804160000) * (10117063154528240294931988480000 : Int) = (-6436204583869101870594651207511 : Int) * 171990073626980085013843804160000 * 2149875920337251062673047552 := rfl
  have hBridge77 : ((q11EdgeS001G003082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082P03AtanValue.hi)) = N3.frac (-6436204583869101870594651207511) (10117063154528240294931988480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (85995036813490042506921902080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-699479846144 : Int) * 85995036813490042506921902080000 ≤ (-54707738963247069440171870542241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23346997792673696836087902633984 rfl
  have hInt80 : (-54707738963247069440171870542241 : Int) * 1099511627776 < ((-699479846144 : Int)+1) * 85995036813490042506921902080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62648039020816345670833999446015 rfl
  have hBridge81 : (rdn ((q11EdgeS001G003082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082P03AtanValue.lo))) = N3.frac (-699479846144) 1099511627776 := root129_rdn_cert (-699479846144 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10117063154528240294931988480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-699479846139 : Int)-1) * 10117063154528240294931988480000 < (-6436204583869101870594651207511 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8807655935284065505268899774463 rfl
  have hInt84 : (-6436204583869101870594651207511 : Int) * 1099511627776 ≤ (-699479846139 : Int) * 10117063154528240294931988480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1309407219244174789663088705536 rfl
  have hBridge85 : (rup ((q11EdgeS001G003082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082P03AtanValue.hi))) = N3.frac (-699479846139) 1099511627776 := root129_rup_cert (-699479846139 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G003082P03.g.lo = N3.frac (-2732343149) (4294967296) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-699479846144 : Int) * 4294967296 = (-2732343149 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G003082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082P03AtanValue.lo))) = q11EdgeS001G003082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G003082P03.g.hi = N3.frac (-699479846139) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-699479846139 : Int) * 1099511627776 = (-699479846139 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G003082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082P03AtanValue.hi))) = q11EdgeS001G003082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G003082P03.l.lo = N3.frac (634112337377) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (634112337377 : Int) * 1099511627776 = (634112337377 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P03LogValue.lo) = q11EdgeS001G003082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G003082P03.l.hi = N3.frac (1268224674759) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1268224674759 : Int) * 2199023255552 = (1268224674759 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P03LogValue.hi) = q11EdgeS001G003082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G003082P03.a.lo = N3.frac (1679939651495) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1679939651495 : Int) * 1099511627776 = (1679939651495 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G003082P03AtanValue.lo = q11EdgeS001G003082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G003082P03.a.hi = N3.frac (1679939651497) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1679939651497 : Int) * 1099511627776 = (1679939651497 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G003082P03AtanValue.hi = q11EdgeS001G003082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G003082P03_exact : edge (q11EdgeS001G003082X - pinnedEdge 3) q11EdgeS001G003082Y = q11EdgeS001G003082P03 := by
  rw [q11EdgeS001G003082P03U_exact]
  exact q11EdgeS001G003082P03AtU_exact

end Li2Lean.P0.Q11Data
end
