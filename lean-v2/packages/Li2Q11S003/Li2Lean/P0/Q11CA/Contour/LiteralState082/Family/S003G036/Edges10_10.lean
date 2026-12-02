/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G036.Coordinates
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
def q11EdgeS003G036082F01U : Rat := ((310658916977906021149 : Rat) / 82178501983928005000)
def q11EdgeS003G036082F01LogArgument : Rat := ((98169663459910259902319577667468435280201 : Rat) / 6753306188322459053755329023280025000000)
def q11EdgeS003G036082F01AtanArgument : Rat := ((310658916977906021149 : Rat) / 40751696431250000000)
theorem q11EdgeS003G036082F01U_exact : q11EdgeS003G036082X + frequencyEdge 1 = q11EdgeS003G036082F01U := by
  have hBridge1 : q11EdgeS003G036082X = N3.frac (187391164002014013649) (82178501983928005000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187391164002014013649 : Int) * 2 + (3 : Int) * 82178501983928005000) * (82178501983928005000 : Int) = (310658916977906021149 : Int) * 82178501983928005000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G036082X + frequencyEdge 1) = N3.frac (310658916977906021149) (82178501983928005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G036082F01U = N3.frac (310658916977906021149) (82178501983928005000) := rfl
  have hInt9 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (310658916977906021149 : Int) * 82178501983928005000 = (310658916977906021149 : Int) * 82178501983928005000 := rfl
  have hBridge12 : (q11EdgeS003G036082X + frequencyEdge 1) = q11EdgeS003G036082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G036082F01LogArgument_exact : q11EdgeS003G036082F01U ^ 2 + q11EdgeS003G036082Y ^ 2 = q11EdgeS003G036082F01LogArgument := by
  have hBridge1 : q11EdgeS003G036082F01U = N3.frac (310658916977906021149) (82178501983928005000) := rfl
  have hInt2 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (310658916977906021149 : Int) * (310658916977906021149 : Int) * (6753306188322459053755329023280025000000 : Int) = (96508962697885505916343015167468435280201 : Int) * 82178501983928005000 * 82178501983928005000 := rfl
  have hBridge6 : (q11EdgeS003G036082F01U * q11EdgeS003G036082F01U) = N3.frac (96508962697885505916343015167468435280201) (6753306188322459053755329023280025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082F01U ^ 2) = (q11EdgeS003G036082F01U * q11EdgeS003G036082F01U) := pow_two q11EdgeS003G036082F01U
  have hBridge8 : (q11EdgeS003G036082F01U ^ 2) = N3.frac (96508962697885505916343015167468435280201) (6753306188322459053755329023280025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082Y = N3.frac (8150339286250000) (16435700396785601) := rfl
  have hInt10 : (16435700396785601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (16435700396785601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (270132247532898362150213160931201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8150339286250000 : Int) * (8150339286250000 : Int) * (270132247532898362150213160931201 : Int) = (66428030480990159439062500000000 : Int) * 16435700396785601 * 16435700396785601 := rfl
  have hBridge14 : (q11EdgeS003G036082Y * q11EdgeS003G036082Y) = N3.frac (66428030480990159439062500000000) (270132247532898362150213160931201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G036082Y ^ 2) = (q11EdgeS003G036082Y * q11EdgeS003G036082Y) := pow_two q11EdgeS003G036082Y
  have hBridge16 : (q11EdgeS003G036082Y ^ 2) = N3.frac (66428030480990159439062500000000) (270132247532898362150213160931201) := hBridge15.trans hBridge14
  have hInt17 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (270132247532898362150213160931201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((96508962697885505916343015167468435280201 : Int) * 270132247532898362150213160931201 + (66428030480990159439062500000000 : Int) * 6753306188322459053755329023280025000000) * (6753306188322459053755329023280025000000 : Int) = (98169663459910259902319577667468435280201 : Int) * 6753306188322459053755329023280025000000 * 270132247532898362150213160931201 := rfl
  have hBridge21 : ((q11EdgeS003G036082F01U ^ 2) + (q11EdgeS003G036082Y ^ 2)) = N3.frac (98169663459910259902319577667468435280201) (6753306188322459053755329023280025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G036082F01LogArgument = N3.frac (98169663459910259902319577667468435280201) (6753306188322459053755329023280025000000) := rfl
  have hInt23 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (98169663459910259902319577667468435280201 : Int) * 6753306188322459053755329023280025000000 = (98169663459910259902319577667468435280201 : Int) * 6753306188322459053755329023280025000000 := rfl
  have hBridge26 : ((q11EdgeS003G036082F01U ^ 2) + (q11EdgeS003G036082Y ^ 2)) = q11EdgeS003G036082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G036082F01AtanArgument_exact : q11EdgeS003G036082F01U / q11EdgeS003G036082Y = q11EdgeS003G036082F01AtanArgument := by
  have hBridge1 : q11EdgeS003G036082F01U = N3.frac (310658916977906021149) (82178501983928005000) := rfl
  have hBridge2 : q11EdgeS003G036082Y = N3.frac (8150339286250000) (16435700396785601) := rfl
  have hInt3 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (16435700396785601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (40751696431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8150339286250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (310658916977906021149 : Int) * 16435700396785601 * (40751696431250000000 : Int) = (310658916977906021149 : Int) * 82178501983928005000 * (8150339286250000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G036082F01U / q11EdgeS003G036082Y) = N3.frac (310658916977906021149) (40751696431250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G036082F01AtanArgument = N3.frac (310658916977906021149) (40751696431250000000) := rfl
  have hInt10 : (40751696431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40751696431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (310658916977906021149 : Int) * 40751696431250000000 = (310658916977906021149 : Int) * 40751696431250000000 := rfl
  have hBridge13 : (q11EdgeS003G036082F01U / q11EdgeS003G036082Y) = q11EdgeS003G036082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G036082F01LogK : Int := 4
def q11EdgeS003G036082F01LogDown : Rat := ((499471497085 : Rat) / 549755813888)
def q11EdgeS003G036082F01LogUp : Rat := ((998942994171 : Rat) / 1099511627776)
def q11EdgeS003G036082F01LogY : Rat := ((-50284316803 : Rat) / 1049227310973)
theorem q11EdgeS003G036082F01LogK_exact : logRed q11EdgeS003G036082F01LogArgument = q11EdgeS003G036082F01LogK := by
  have hBridge1 : q11EdgeS003G036082F01LogArgument = N3.frac (98169663459910259902319577667468435280201) (6753306188322459053755329023280025000000) := rfl
  have hInt2 : (6753306188322459053755329023280025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (941126791549061372740498220335293759801 : Int) * 98169663459910259902319577667468435280201 + (-13680721386397917866428728163798130796329 : Int) * 6753306188322459053755329023280025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G036082F01LogArgument.num = (98169663459910259902319577667468435280201 : Int) ∧ q11EdgeS003G036082F01LogArgument.den = (6753306188322459053755329023280025000000 : Nat) := N3.canonical hInt2 (941126791549061372740498220335293759801) (-13680721386397917866428728163798130796329) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 98169663459910259902319577667468435280201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (98169663459910259902319577667468435280201 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 98169663459910259902319577667468435280201 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6753306188322459053755329023280025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6753306188322459053755329023280025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6753306188322459053755329023280025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (108052899013159344860085264372480400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (98169663459910259902319577667468435280201 : Int) * 1 * (108052899013159344860085264372480400000000 : Int) = (98169663459910259902319577667468435280201 : Int) * 6753306188322459053755329023280025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS003G036082F01LogArgument / pow2z (4 : Int)) = N3.frac (98169663459910259902319577667468435280201) (108052899013159344860085264372480400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (108052899013159344860085264372480400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 108052899013159344860085264372480399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (98169663459910259902319577667468435280201 : Int) * 3 ≤ (4 : Int) * 108052899013159344860085264372480400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 137702605672906599733382324487516294159397 rfl
  have hBridge42 : (q11EdgeS003G036082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (108052899013159344860085264372480400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 108052899013159344860085264372480399999999 rfl
  have hInt45 : (2 : Int) * 108052899013159344860085264372480400000000 ≤ (98169663459910259902319577667468435280201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 78403192353412089986788204257444505840603 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G036082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 132 = 4 := rfl
  have he : (Nat.log2 q11EdgeS003G036082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G036082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 98169663459910259902319577667468435280201 : Int) - (Nat.log2 6753306188322459053755329023280025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G036082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS003G036082F01LogDown_exact : rdn (q11EdgeS003G036082F01LogArgument / pow2z q11EdgeS003G036082F01LogK) = q11EdgeS003G036082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G036082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G036082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G036082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082F01LogArgument = N3.frac (98169663459910259902319577667468435280201) (6753306188322459053755329023280025000000) := rfl
  have hInt10 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (108052899013159344860085264372480400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (98169663459910259902319577667468435280201 : Int) * 1 * (108052899013159344860085264372480400000000 : Int) = (98169663459910259902319577667468435280201 : Int) * 6753306188322459053755329023280025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082F01LogArgument / pow2z q11EdgeS003G036082F01LogK) = N3.frac (98169663459910259902319577667468435280201) (108052899013159344860085264372480400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (108052899013159344860085264372480400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (998942994170 : Int) * 108052899013159344860085264372480400000000 ≤ (98169663459910259902319577667468435280201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74003798233447885569479590394240174462976 rfl
  have hInt18 : (98169663459910259902319577667468435280201 : Int) * 1099511627776 < ((998942994170 : Int)+1) * 108052899013159344860085264372480400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34049100779711459290605673978240225537023 rfl
  have hBridge19 : (rdn (q11EdgeS003G036082F01LogArgument / pow2z q11EdgeS003G036082F01LogK)) = N3.frac (998942994170) 1099511627776 := root129_rdn_cert (998942994170 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G036082F01LogDown = N3.frac (499471497085) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (998942994170 : Int) * 549755813888 = (499471497085 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G036082F01LogArgument / pow2z q11EdgeS003G036082F01LogK)) = q11EdgeS003G036082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G036082F01LogUp_exact : rup (q11EdgeS003G036082F01LogArgument / pow2z q11EdgeS003G036082F01LogK) = q11EdgeS003G036082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G036082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G036082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G036082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082F01LogArgument = N3.frac (98169663459910259902319577667468435280201) (6753306188322459053755329023280025000000) := rfl
  have hInt10 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (108052899013159344860085264372480400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (98169663459910259902319577667468435280201 : Int) * 1 * (108052899013159344860085264372480400000000 : Int) = (98169663459910259902319577667468435280201 : Int) * 6753306188322459053755329023280025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082F01LogArgument / pow2z q11EdgeS003G036082F01LogK) = N3.frac (98169663459910259902319577667468435280201) (108052899013159344860085264372480400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (108052899013159344860085264372480400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((998942994171 : Int)-1) * 108052899013159344860085264372480400000000 < (98169663459910259902319577667468435280201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74003798233447885569479590394240174462975 rfl
  have hInt18 : (98169663459910259902319577667468435280201 : Int) * 1099511627776 ≤ (998942994171 : Int) * 108052899013159344860085264372480400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34049100779711459290605673978240225537024 rfl
  have hBridge19 : (rup (q11EdgeS003G036082F01LogArgument / pow2z q11EdgeS003G036082F01LogK)) = N3.frac (998942994171) 1099511627776 := root129_rup_cert (998942994171 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G036082F01LogUp = N3.frac (998942994171) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (998942994171 : Int) * 1099511627776 = (998942994171 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G036082F01LogArgument / pow2z q11EdgeS003G036082F01LogK)) = q11EdgeS003G036082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G036082F01LogY_exact : logCoordinate q11EdgeS003G036082F01LogDown = q11EdgeS003G036082F01LogY := by
  have hBridge1 : q11EdgeS003G036082F01LogDown = N3.frac (499471497085) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((499471497085 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-50284316803 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G036082F01LogDown - (1 : Rat)) = N3.frac (-50284316803) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((499471497085 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1049227310973 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G036082F01LogDown + (1 : Rat)) = N3.frac (1049227310973) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1049227310973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1049227310973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-50284316803 : Int) * 549755813888 * (1049227310973 : Int) = (-50284316803 : Int) * 549755813888 * (1049227310973 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G036082F01LogDown - (1 : Rat)) / (q11EdgeS003G036082F01LogDown + (1 : Rat))) = N3.frac (-50284316803) (1049227310973) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G036082F01LogDown = ((q11EdgeS003G036082F01LogDown - (1 : Rat)) / (q11EdgeS003G036082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G036082F01LogDown = N3.frac (-50284316803) (1049227310973) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G036082F01LogY = N3.frac (-50284316803) (1049227310973) := rfl
  have hInt23 : (1049227310973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1049227310973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-50284316803 : Int) * 1049227310973 = (-50284316803 : Int) * 1049227310973 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G036082F01LogDown = q11EdgeS003G036082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G036082F01LogH0 : Rat := ((29666760798451897250555617044076832811375243820837042917560545235613377058892364672415108744406422543644043137954405029948 : Rat) / 29644033854177990329680031504814180240990932520635223144430031491906275710451115436767381741430024027391893043270254618565)
def q11EdgeS003G036082F01LogH1 : Rat := ((8988266471689772499819689679170844805419184881353045731387559717209136460383153827738633544329087 : Rat) / 26927629762872937680293135369560626331338236725323452376451350551165216519336214563012333981995485)
def q11EdgeS003G036082F01LogH2 : Rat := ((4900068315015618573931302560870333957989120122062899338408003122789406688 : Rat) / 24460140890851338366712847456359968705045744893510509734109554307479238965)
def q11EdgeS003G036082F01LogH3 : Rat := ((4451704909795981532139103173733725596055112794317 : Rat) / 31106261365614172662937697316655846486792458572319)
def q11EdgeS003G036082F01LogH4 : Rat := ((449348669024261374871900 : Rat) / 4036552483669318969424673)
def q11EdgeS003G036082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G036082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G036082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G036082F01LogP1 : Rat := ((2528512516344468140809 : Rat) / 1100877950091632446206729)
def q11EdgeS003G036082F01LogP2 : Rat := ((6393375545310634266916272030920409051174481 : Rat) / 1211932260997954779075494700648929083901004879441)
def q11EdgeS003G036082F01LogP3 : Rat := ((16165730088008578039383159278544208169894799575216045207935495129 : Rat) / 1334189503137345729093428043074180111184313357827845985496884780407958489)
def q11EdgeS003G036082F01LogP4 : Rat := ((40875250863376050076179485977890663874753296281643983727079076001616768384285505619361 : Rat) / 1468779805247614782561443747430579618072994730472188311442800939154466355600157157982490944472481)
def q11EdgeS003G036082F01LogP5 : Rat := ((103353583416766370302271203796302673239452048324808081913702007700310414873541536359396219394823805704603049 : Rat) / 1616947301136981290709819900262591649508596319307375807878001717740342311479151751096402640441637674221375984178377524649)
def q11EdgeS003G036082F01LogP6 : Rat := ((261330829278345828282704847402076616732023493770144752773102221293113570467878862194270728818052628471559431677459744542382726641 : Rat) / 1780061630281877469095530652011011235725829696681681987132322860733648536534990623470789769851897295536530241432039825331698458278224968747163121)
theorem q11EdgeS003G036082F01LogH6_exact : hsum (q11EdgeS003G036082F01LogY ^ 2) 6 0 = q11EdgeS003G036082F01LogH6 := by
  have hBridge1 : q11EdgeS003G036082F01LogY = N3.frac (-50284316803) (1049227310973) := rfl
  have hInt2 : (1049227310973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1049227310973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100877950091632446206729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50284316803 : Int) * (-50284316803 : Int) * (1100877950091632446206729 : Int) = (2528512516344468140809 : Int) * 1049227310973 * 1049227310973 := rfl
  have hBridge6 : (q11EdgeS003G036082F01LogY * q11EdgeS003G036082F01LogY) = N3.frac (2528512516344468140809) (1100877950091632446206729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082F01LogY ^ 2) = (q11EdgeS003G036082F01LogY * q11EdgeS003G036082F01LogY) := pow_two q11EdgeS003G036082F01LogY
  have hBridge8 : (q11EdgeS003G036082F01LogY ^ 2) = N3.frac (2528512516344468140809) (1100877950091632446206729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G036082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G036082F01LogH5_exact : hsum (q11EdgeS003G036082F01LogY ^ 2) 5 1 = q11EdgeS003G036082F01LogH5 := by
  have hBridge1 : q11EdgeS003G036082F01LogY = N3.frac (-50284316803) (1049227310973) := rfl
  have hInt2 : (1049227310973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1049227310973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100877950091632446206729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50284316803 : Int) * (-50284316803 : Int) * (1100877950091632446206729 : Int) = (2528512516344468140809 : Int) * 1049227310973 * 1049227310973 := rfl
  have hBridge6 : (q11EdgeS003G036082F01LogY * q11EdgeS003G036082F01LogY) = N3.frac (2528512516344468140809) (1100877950091632446206729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082F01LogY ^ 2) = (q11EdgeS003G036082F01LogY * q11EdgeS003G036082F01LogY) := pow_two q11EdgeS003G036082F01LogY
  have hBridge8 : (q11EdgeS003G036082F01LogY ^ 2) = N3.frac (2528512516344468140809) (1100877950091632446206729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1100877950091632446206729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2528512516344468140809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1100877950091632446206729 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G036082F01LogY ^ 2) * q11EdgeS003G036082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G036082F01LogY ^ 2) * q11EdgeS003G036082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G036082F01LogY ^ 2) * q11EdgeS003G036082F01LogH6)) = q11EdgeS003G036082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082F01LogY ^ 2) 5 0 q11EdgeS003G036082F01LogH6 q11EdgeS003G036082F01LogH5 q11EdgeS003G036082F01LogH6_exact hBridge32
theorem q11EdgeS003G036082F01LogH4_exact : hsum (q11EdgeS003G036082F01LogY ^ 2) 4 2 = q11EdgeS003G036082F01LogH4 := by
  have hBridge1 : q11EdgeS003G036082F01LogY = N3.frac (-50284316803) (1049227310973) := rfl
  have hInt2 : (1049227310973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1049227310973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100877950091632446206729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50284316803 : Int) * (-50284316803 : Int) * (1100877950091632446206729 : Int) = (2528512516344468140809 : Int) * 1049227310973 * 1049227310973 := rfl
  have hBridge6 : (q11EdgeS003G036082F01LogY * q11EdgeS003G036082F01LogY) = N3.frac (2528512516344468140809) (1100877950091632446206729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082F01LogY ^ 2) = (q11EdgeS003G036082F01LogY * q11EdgeS003G036082F01LogY) := pow_two q11EdgeS003G036082F01LogY
  have hBridge8 : (q11EdgeS003G036082F01LogY ^ 2) = N3.frac (2528512516344468140809) (1100877950091632446206729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082F01LogH4 = N3.frac (449348669024261374871900) (4036552483669318969424673) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1100877950091632446206729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12109657451007956908274019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2528512516344468140809 : Int) * (1 : Int) * (12109657451007956908274019 : Int) = (2528512516344468140809 : Int) * 1100877950091632446206729 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G036082F01LogY ^ 2) * q11EdgeS003G036082F01LogH5) = N3.frac (2528512516344468140809) (12109657451007956908274019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12109657451007956908274019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4036552483669318969424673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12109657451007956908274019 + (2528512516344468140809 : Int) * 9) * (4036552483669318969424673 : Int) = (449348669024261374871900 : Int) * 9 * 12109657451007956908274019 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G036082F01LogY ^ 2) * q11EdgeS003G036082F01LogH5)) = N3.frac (449348669024261374871900) (4036552483669318969424673) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4036552483669318969424673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4036552483669318969424673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (449348669024261374871900 : Int) * 4036552483669318969424673 = (449348669024261374871900 : Int) * 4036552483669318969424673 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G036082F01LogY ^ 2) * q11EdgeS003G036082F01LogH5)) = q11EdgeS003G036082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082F01LogY ^ 2) 4 1 q11EdgeS003G036082F01LogH5 q11EdgeS003G036082F01LogH4 q11EdgeS003G036082F01LogH5_exact hBridge32
theorem q11EdgeS003G036082F01LogH3_exact : hsum (q11EdgeS003G036082F01LogY ^ 2) 3 3 = q11EdgeS003G036082F01LogH3 := by
  have hBridge1 : q11EdgeS003G036082F01LogY = N3.frac (-50284316803) (1049227310973) := rfl
  have hInt2 : (1049227310973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1049227310973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100877950091632446206729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50284316803 : Int) * (-50284316803 : Int) * (1100877950091632446206729 : Int) = (2528512516344468140809 : Int) * 1049227310973 * 1049227310973 := rfl
  have hBridge6 : (q11EdgeS003G036082F01LogY * q11EdgeS003G036082F01LogY) = N3.frac (2528512516344468140809) (1100877950091632446206729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082F01LogY ^ 2) = (q11EdgeS003G036082F01LogY * q11EdgeS003G036082F01LogY) := pow_two q11EdgeS003G036082F01LogY
  have hBridge8 : (q11EdgeS003G036082F01LogY ^ 2) = N3.frac (2528512516344468140809) (1100877950091632446206729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082F01LogH3 = N3.frac (4451704909795981532139103173733725596055112794317) (31106261365614172662937697316655846486792458572319) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082F01LogH4 = N3.frac (449348669024261374871900) (4036552483669318969424673) := rfl
  have hInt19 : (1100877950091632446206729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4036552483669318969424673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4443751623659167523276813902379406640970351224617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2528512516344468140809 : Int) * (449348669024261374871900 : Int) * (4443751623659167523276813902379406640970351224617 : Int) = (1136183733830572694612753050616993583537367100 : Int) * 1100877950091632446206729 * 4036552483669318969424673 := rfl
  have hBridge23 : ((q11EdgeS003G036082F01LogY ^ 2) * q11EdgeS003G036082F01LogH4) = N3.frac (1136183733830572694612753050616993583537367100) (4443751623659167523276813902379406640970351224617) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4443751623659167523276813902379406640970351224617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31106261365614172662937697316655846486792458572319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4443751623659167523276813902379406640970351224617 + (1136183733830572694612753050616993583537367100 : Int) * 7) * (31106261365614172662937697316655846486792458572319 : Int) = (4451704909795981532139103173733725596055112794317 : Int) * 7 * 4443751623659167523276813902379406640970351224617 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G036082F01LogY ^ 2) * q11EdgeS003G036082F01LogH4)) = N3.frac (4451704909795981532139103173733725596055112794317) (31106261365614172662937697316655846486792458572319) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31106261365614172662937697316655846486792458572319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31106261365614172662937697316655846486792458572319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4451704909795981532139103173733725596055112794317 : Int) * 31106261365614172662937697316655846486792458572319 = (4451704909795981532139103173733725596055112794317 : Int) * 31106261365614172662937697316655846486792458572319 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G036082F01LogY ^ 2) * q11EdgeS003G036082F01LogH4)) = q11EdgeS003G036082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082F01LogY ^ 2) 3 2 q11EdgeS003G036082F01LogH4 q11EdgeS003G036082F01LogH3 q11EdgeS003G036082F01LogH4_exact hBridge32
theorem q11EdgeS003G036082F01LogH2_exact : hsum (q11EdgeS003G036082F01LogY ^ 2) 2 4 = q11EdgeS003G036082F01LogH2 := by
  have hBridge1 : q11EdgeS003G036082F01LogY = N3.frac (-50284316803) (1049227310973) := rfl
  have hInt2 : (1049227310973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1049227310973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100877950091632446206729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50284316803 : Int) * (-50284316803 : Int) * (1100877950091632446206729 : Int) = (2528512516344468140809 : Int) * 1049227310973 * 1049227310973 := rfl
  have hBridge6 : (q11EdgeS003G036082F01LogY * q11EdgeS003G036082F01LogY) = N3.frac (2528512516344468140809) (1100877950091632446206729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082F01LogY ^ 2) = (q11EdgeS003G036082F01LogY * q11EdgeS003G036082F01LogY) := pow_two q11EdgeS003G036082F01LogY
  have hBridge8 : (q11EdgeS003G036082F01LogY ^ 2) = N3.frac (2528512516344468140809) (1100877950091632446206729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082F01LogH2 = N3.frac (4900068315015618573931302560870333957989120122062899338408003122789406688) (24460140890851338366712847456359968705045744893510509734109554307479238965) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082F01LogH3 = N3.frac (4451704909795981532139103173733725596055112794317) (31106261365614172662937697316655846486792458572319) := rfl
  have hInt19 : (1100877950091632446206729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31106261365614172662937697316655846486792458572319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4892028178170267673342569491271993741009148978702101946821910861495847793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2528512516344468140809 : Int) * (4451704909795981532139103173733725596055112794317 : Int) * (4892028178170267673342569491271993741009148978702101946821910861495847793 : Int) = (1608027369070180117746613919668043395994228672159478317218452258711779 : Int) * 1100877950091632446206729 * 31106261365614172662937697316655846486792458572319 := rfl
  have hBridge23 : ((q11EdgeS003G036082F01LogY ^ 2) * q11EdgeS003G036082F01LogH3) = N3.frac (1608027369070180117746613919668043395994228672159478317218452258711779) (4892028178170267673342569491271993741009148978702101946821910861495847793) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4892028178170267673342569491271993741009148978702101946821910861495847793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24460140890851338366712847456359968705045744893510509734109554307479238965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4892028178170267673342569491271993741009148978702101946821910861495847793 + (1608027369070180117746613919668043395994228672159478317218452258711779 : Int) * 5) * (24460140890851338366712847456359968705045744893510509734109554307479238965 : Int) = (4900068315015618573931302560870333957989120122062899338408003122789406688 : Int) * 5 * 4892028178170267673342569491271993741009148978702101946821910861495847793 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G036082F01LogY ^ 2) * q11EdgeS003G036082F01LogH3)) = N3.frac (4900068315015618573931302560870333957989120122062899338408003122789406688) (24460140890851338366712847456359968705045744893510509734109554307479238965) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24460140890851338366712847456359968705045744893510509734109554307479238965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24460140890851338366712847456359968705045744893510509734109554307479238965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4900068315015618573931302560870333957989120122062899338408003122789406688 : Int) * 24460140890851338366712847456359968705045744893510509734109554307479238965 = (4900068315015618573931302560870333957989120122062899338408003122789406688 : Int) * 24460140890851338366712847456359968705045744893510509734109554307479238965 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G036082F01LogY ^ 2) * q11EdgeS003G036082F01LogH3)) = q11EdgeS003G036082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082F01LogY ^ 2) 2 3 q11EdgeS003G036082F01LogH3 q11EdgeS003G036082F01LogH2 q11EdgeS003G036082F01LogH3_exact hBridge32
theorem q11EdgeS003G036082F01LogH1_exact : hsum (q11EdgeS003G036082F01LogY ^ 2) 1 5 = q11EdgeS003G036082F01LogH1 := by
  have hBridge1 : q11EdgeS003G036082F01LogY = N3.frac (-50284316803) (1049227310973) := rfl
  have hInt2 : (1049227310973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1049227310973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100877950091632446206729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50284316803 : Int) * (-50284316803 : Int) * (1100877950091632446206729 : Int) = (2528512516344468140809 : Int) * 1049227310973 * 1049227310973 := rfl
  have hBridge6 : (q11EdgeS003G036082F01LogY * q11EdgeS003G036082F01LogY) = N3.frac (2528512516344468140809) (1100877950091632446206729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082F01LogY ^ 2) = (q11EdgeS003G036082F01LogY * q11EdgeS003G036082F01LogY) := pow_two q11EdgeS003G036082F01LogY
  have hBridge8 : (q11EdgeS003G036082F01LogY ^ 2) = N3.frac (2528512516344468140809) (1100877950091632446206729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082F01LogH1 = N3.frac (8988266471689772499819689679170844805419184881353045731387559717209136460383153827738633544329087) (26927629762872937680293135369560626331338236725323452376451350551165216519336214563012333981995485) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082F01LogH2 = N3.frac (4900068315015618573931302560870333957989120122062899338408003122789406688) (24460140890851338366712847456359968705045744893510509734109554307479238965) := rfl
  have hInt19 : (1100877950091632446206729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24460140890851338366712847456359968705045744893510509734109554307479238965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26927629762872937680293135369560626331338236725323452376451350551165216519336214563012333981995485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2528512516344468140809 : Int) * (4900068315015618573931302560870333957989120122062899338408003122789406688 : Int) * (26927629762872937680293135369560626331338236725323452376451350551165216519336214563012333981995485 : Int) = (12389884065459939721977889317302694973105972911894939237109533487397620604415640067855550330592 : Int) * 1100877950091632446206729 * 24460140890851338366712847456359968705045744893510509734109554307479238965 := rfl
  have hBridge23 : ((q11EdgeS003G036082F01LogY ^ 2) * q11EdgeS003G036082F01LogH2) = N3.frac (12389884065459939721977889317302694973105972911894939237109533487397620604415640067855550330592) (26927629762872937680293135369560626331338236725323452376451350551165216519336214563012333981995485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26927629762872937680293135369560626331338236725323452376451350551165216519336214563012333981995485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (26927629762872937680293135369560626331338236725323452376451350551165216519336214563012333981995485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 26927629762872937680293135369560626331338236725323452376451350551165216519336214563012333981995485 + (12389884065459939721977889317302694973105972911894939237109533487397620604415640067855550330592 : Int) * 3) * (26927629762872937680293135369560626331338236725323452376451350551165216519336214563012333981995485 : Int) = (8988266471689772499819689679170844805419184881353045731387559717209136460383153827738633544329087 : Int) * 3 * 26927629762872937680293135369560626331338236725323452376451350551165216519336214563012333981995485 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G036082F01LogY ^ 2) * q11EdgeS003G036082F01LogH2)) = N3.frac (8988266471689772499819689679170844805419184881353045731387559717209136460383153827738633544329087) (26927629762872937680293135369560626331338236725323452376451350551165216519336214563012333981995485) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26927629762872937680293135369560626331338236725323452376451350551165216519336214563012333981995485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26927629762872937680293135369560626331338236725323452376451350551165216519336214563012333981995485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8988266471689772499819689679170844805419184881353045731387559717209136460383153827738633544329087 : Int) * 26927629762872937680293135369560626331338236725323452376451350551165216519336214563012333981995485 = (8988266471689772499819689679170844805419184881353045731387559717209136460383153827738633544329087 : Int) * 26927629762872937680293135369560626331338236725323452376451350551165216519336214563012333981995485 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G036082F01LogY ^ 2) * q11EdgeS003G036082F01LogH2)) = q11EdgeS003G036082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082F01LogY ^ 2) 1 4 q11EdgeS003G036082F01LogH2 q11EdgeS003G036082F01LogH1 q11EdgeS003G036082F01LogH2_exact hBridge32
theorem q11EdgeS003G036082F01LogH0_exact : hsum (q11EdgeS003G036082F01LogY ^ 2) 0 6 = q11EdgeS003G036082F01LogH0 := by
  have hBridge1 : q11EdgeS003G036082F01LogY = N3.frac (-50284316803) (1049227310973) := rfl
  have hInt2 : (1049227310973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1049227310973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100877950091632446206729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50284316803 : Int) * (-50284316803 : Int) * (1100877950091632446206729 : Int) = (2528512516344468140809 : Int) * 1049227310973 * 1049227310973 := rfl
  have hBridge6 : (q11EdgeS003G036082F01LogY * q11EdgeS003G036082F01LogY) = N3.frac (2528512516344468140809) (1100877950091632446206729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082F01LogY ^ 2) = (q11EdgeS003G036082F01LogY * q11EdgeS003G036082F01LogY) := pow_two q11EdgeS003G036082F01LogY
  have hBridge8 : (q11EdgeS003G036082F01LogY ^ 2) = N3.frac (2528512516344468140809) (1100877950091632446206729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082F01LogH0 = N3.frac (29666760798451897250555617044076832811375243820837042917560545235613377058892364672415108744406422543644043137954405029948) (29644033854177990329680031504814180240990932520635223144430031491906275710451115436767381741430024027391893043270254618565) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082F01LogH1 = N3.frac (8988266471689772499819689679170844805419184881353045731387559717209136460383153827738633544329087) (26927629762872937680293135369560626331338236725323452376451350551165216519336214563012333981995485) := rfl
  have hInt19 : (1100877950091632446206729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (26927629762872937680293135369560626331338236725323452376451350551165216519336214563012333981995485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29644033854177990329680031504814180240990932520635223144430031491906275710451115436767381741430024027391893043270254618565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2528512516344468140809 : Int) * (8988266471689772499819689679170844805419184881353045731387559717209136460383153827738633544329087 : Int) * (29644033854177990329680031504814180240990932520635223144430031491906275710451115436767381741430024027391893043270254618565 : Int) = (22726944273906920875585539262652570384311300201819773130513743707101348441249235647727002976398516252150094684150411383 : Int) * 1100877950091632446206729 * 26927629762872937680293135369560626331338236725323452376451350551165216519336214563012333981995485 := rfl
  have hBridge23 : ((q11EdgeS003G036082F01LogY ^ 2) * q11EdgeS003G036082F01LogH1) = N3.frac (22726944273906920875585539262652570384311300201819773130513743707101348441249235647727002976398516252150094684150411383) (29644033854177990329680031504814180240990932520635223144430031491906275710451115436767381741430024027391893043270254618565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29644033854177990329680031504814180240990932520635223144430031491906275710451115436767381741430024027391893043270254618565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29644033854177990329680031504814180240990932520635223144430031491906275710451115436767381741430024027391893043270254618565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 29644033854177990329680031504814180240990932520635223144430031491906275710451115436767381741430024027391893043270254618565 + (22726944273906920875585539262652570384311300201819773130513743707101348441249235647727002976398516252150094684150411383 : Int) * 1) * (29644033854177990329680031504814180240990932520635223144430031491906275710451115436767381741430024027391893043270254618565 : Int) = (29666760798451897250555617044076832811375243820837042917560545235613377058892364672415108744406422543644043137954405029948 : Int) * 1 * 29644033854177990329680031504814180240990932520635223144430031491906275710451115436767381741430024027391893043270254618565 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G036082F01LogY ^ 2) * q11EdgeS003G036082F01LogH1)) = N3.frac (29666760798451897250555617044076832811375243820837042917560545235613377058892364672415108744406422543644043137954405029948) (29644033854177990329680031504814180240990932520635223144430031491906275710451115436767381741430024027391893043270254618565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29644033854177990329680031504814180240990932520635223144430031491906275710451115436767381741430024027391893043270254618565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29644033854177990329680031504814180240990932520635223144430031491906275710451115436767381741430024027391893043270254618565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (29666760798451897250555617044076832811375243820837042917560545235613377058892364672415108744406422543644043137954405029948 : Int) * 29644033854177990329680031504814180240990932520635223144430031491906275710451115436767381741430024027391893043270254618565 = (29666760798451897250555617044076832811375243820837042917560545235613377058892364672415108744406422543644043137954405029948 : Int) * 29644033854177990329680031504814180240990932520635223144430031491906275710451115436767381741430024027391893043270254618565 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G036082F01LogY ^ 2) * q11EdgeS003G036082F01LogH1)) = q11EdgeS003G036082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082F01LogY ^ 2) 0 5 q11EdgeS003G036082F01LogH1 q11EdgeS003G036082F01LogH0 q11EdgeS003G036082F01LogH1_exact hBridge32
theorem q11EdgeS003G036082F01LogP0_exact : (q11EdgeS003G036082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G036082F01LogP0 := by
  have hBridge1 : q11EdgeS003G036082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G036082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G036082F01LogP1_exact : (q11EdgeS003G036082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G036082F01LogP1 := by
  have hBridge1 : q11EdgeS003G036082F01LogP1 = N3.frac (2528512516344468140809) (1100877950091632446206729) := rfl
  have hBridge2 : q11EdgeS003G036082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G036082F01LogY = N3.frac (-50284316803) (1049227310973) := rfl
  have hInt4 : (1049227310973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1049227310973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100877950091632446206729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50284316803 : Int) * (-50284316803 : Int) * (1100877950091632446206729 : Int) = (2528512516344468140809 : Int) * 1049227310973 * 1049227310973 := rfl
  have hBridge8 : (q11EdgeS003G036082F01LogY * q11EdgeS003G036082F01LogY) = N3.frac (2528512516344468140809) (1100877950091632446206729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082F01LogY ^ 2) = (q11EdgeS003G036082F01LogY * q11EdgeS003G036082F01LogY) := pow_two q11EdgeS003G036082F01LogY
  have hBridge10 : (q11EdgeS003G036082F01LogY ^ 2) = N3.frac (2528512516344468140809) (1100877950091632446206729) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100877950091632446206729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1100877950091632446206729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2528512516344468140809 : Int) * (1100877950091632446206729 : Int) = (2528512516344468140809 : Int) * 1 * 1100877950091632446206729 := rfl
  have hBridge15 : (q11EdgeS003G036082F01LogP0 * (q11EdgeS003G036082F01LogY ^ 2)) = N3.frac (2528512516344468140809) (1100877950091632446206729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1100877950091632446206729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1100877950091632446206729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2528512516344468140809 : Int) * 1100877950091632446206729 = (2528512516344468140809 : Int) * 1100877950091632446206729 := rfl
  have hBridge19 : (q11EdgeS003G036082F01LogP0 * (q11EdgeS003G036082F01LogY ^ 2)) = q11EdgeS003G036082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082F01LogY ^ 2) 0 q11EdgeS003G036082F01LogP0 q11EdgeS003G036082F01LogP1 q11EdgeS003G036082F01LogP0_exact hBridge19
theorem q11EdgeS003G036082F01LogP2_exact : (q11EdgeS003G036082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G036082F01LogP2 := by
  have hBridge1 : q11EdgeS003G036082F01LogP2 = N3.frac (6393375545310634266916272030920409051174481) (1211932260997954779075494700648929083901004879441) := rfl
  have hBridge2 : q11EdgeS003G036082F01LogP1 = N3.frac (2528512516344468140809) (1100877950091632446206729) := rfl
  have hBridge3 : q11EdgeS003G036082F01LogY = N3.frac (-50284316803) (1049227310973) := rfl
  have hInt4 : (1049227310973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1049227310973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100877950091632446206729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50284316803 : Int) * (-50284316803 : Int) * (1100877950091632446206729 : Int) = (2528512516344468140809 : Int) * 1049227310973 * 1049227310973 := rfl
  have hBridge8 : (q11EdgeS003G036082F01LogY * q11EdgeS003G036082F01LogY) = N3.frac (2528512516344468140809) (1100877950091632446206729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082F01LogY ^ 2) = (q11EdgeS003G036082F01LogY * q11EdgeS003G036082F01LogY) := pow_two q11EdgeS003G036082F01LogY
  have hBridge10 : (q11EdgeS003G036082F01LogY ^ 2) = N3.frac (2528512516344468140809) (1100877950091632446206729) := hBridge9.trans hBridge8
  have hInt11 : (1100877950091632446206729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100877950091632446206729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1211932260997954779075494700648929083901004879441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2528512516344468140809 : Int) * (2528512516344468140809 : Int) * (1211932260997954779075494700648929083901004879441 : Int) = (6393375545310634266916272030920409051174481 : Int) * 1100877950091632446206729 * 1100877950091632446206729 := rfl
  have hBridge15 : (q11EdgeS003G036082F01LogP1 * (q11EdgeS003G036082F01LogY ^ 2)) = N3.frac (6393375545310634266916272030920409051174481) (1211932260997954779075494700648929083901004879441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1211932260997954779075494700648929083901004879441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1211932260997954779075494700648929083901004879441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6393375545310634266916272030920409051174481 : Int) * 1211932260997954779075494700648929083901004879441 = (6393375545310634266916272030920409051174481 : Int) * 1211932260997954779075494700648929083901004879441 := rfl
  have hBridge19 : (q11EdgeS003G036082F01LogP1 * (q11EdgeS003G036082F01LogY ^ 2)) = q11EdgeS003G036082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082F01LogY ^ 2) 1 q11EdgeS003G036082F01LogP1 q11EdgeS003G036082F01LogP2 q11EdgeS003G036082F01LogP1_exact hBridge19
theorem q11EdgeS003G036082F01LogP3_exact : (q11EdgeS003G036082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G036082F01LogP3 := by
  have hBridge1 : q11EdgeS003G036082F01LogP3 = N3.frac (16165730088008578039383159278544208169894799575216045207935495129) (1334189503137345729093428043074180111184313357827845985496884780407958489) := rfl
  have hBridge2 : q11EdgeS003G036082F01LogP2 = N3.frac (6393375545310634266916272030920409051174481) (1211932260997954779075494700648929083901004879441) := rfl
  have hBridge3 : q11EdgeS003G036082F01LogY = N3.frac (-50284316803) (1049227310973) := rfl
  have hInt4 : (1049227310973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1049227310973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100877950091632446206729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50284316803 : Int) * (-50284316803 : Int) * (1100877950091632446206729 : Int) = (2528512516344468140809 : Int) * 1049227310973 * 1049227310973 := rfl
  have hBridge8 : (q11EdgeS003G036082F01LogY * q11EdgeS003G036082F01LogY) = N3.frac (2528512516344468140809) (1100877950091632446206729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082F01LogY ^ 2) = (q11EdgeS003G036082F01LogY * q11EdgeS003G036082F01LogY) := pow_two q11EdgeS003G036082F01LogY
  have hBridge10 : (q11EdgeS003G036082F01LogY ^ 2) = N3.frac (2528512516344468140809) (1100877950091632446206729) := hBridge9.trans hBridge8
  have hInt11 : (1211932260997954779075494700648929083901004879441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100877950091632446206729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1334189503137345729093428043074180111184313357827845985496884780407958489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6393375545310634266916272030920409051174481 : Int) * (2528512516344468140809 : Int) * (1334189503137345729093428043074180111184313357827845985496884780407958489 : Int) = (16165730088008578039383159278544208169894799575216045207935495129 : Int) * 1211932260997954779075494700648929083901004879441 * 1100877950091632446206729 := rfl
  have hBridge15 : (q11EdgeS003G036082F01LogP2 * (q11EdgeS003G036082F01LogY ^ 2)) = N3.frac (16165730088008578039383159278544208169894799575216045207935495129) (1334189503137345729093428043074180111184313357827845985496884780407958489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1334189503137345729093428043074180111184313357827845985496884780407958489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1334189503137345729093428043074180111184313357827845985496884780407958489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16165730088008578039383159278544208169894799575216045207935495129 : Int) * 1334189503137345729093428043074180111184313357827845985496884780407958489 = (16165730088008578039383159278544208169894799575216045207935495129 : Int) * 1334189503137345729093428043074180111184313357827845985496884780407958489 := rfl
  have hBridge19 : (q11EdgeS003G036082F01LogP2 * (q11EdgeS003G036082F01LogY ^ 2)) = q11EdgeS003G036082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082F01LogY ^ 2) 2 q11EdgeS003G036082F01LogP2 q11EdgeS003G036082F01LogP3 q11EdgeS003G036082F01LogP2_exact hBridge19
theorem q11EdgeS003G036082F01LogP4_exact : (q11EdgeS003G036082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G036082F01LogP4 := by
  have hBridge1 : q11EdgeS003G036082F01LogP4 = N3.frac (40875250863376050076179485977890663874753296281643983727079076001616768384285505619361) (1468779805247614782561443747430579618072994730472188311442800939154466355600157157982490944472481) := rfl
  have hBridge2 : q11EdgeS003G036082F01LogP3 = N3.frac (16165730088008578039383159278544208169894799575216045207935495129) (1334189503137345729093428043074180111184313357827845985496884780407958489) := rfl
  have hBridge3 : q11EdgeS003G036082F01LogY = N3.frac (-50284316803) (1049227310973) := rfl
  have hInt4 : (1049227310973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1049227310973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100877950091632446206729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50284316803 : Int) * (-50284316803 : Int) * (1100877950091632446206729 : Int) = (2528512516344468140809 : Int) * 1049227310973 * 1049227310973 := rfl
  have hBridge8 : (q11EdgeS003G036082F01LogY * q11EdgeS003G036082F01LogY) = N3.frac (2528512516344468140809) (1100877950091632446206729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082F01LogY ^ 2) = (q11EdgeS003G036082F01LogY * q11EdgeS003G036082F01LogY) := pow_two q11EdgeS003G036082F01LogY
  have hBridge10 : (q11EdgeS003G036082F01LogY ^ 2) = N3.frac (2528512516344468140809) (1100877950091632446206729) := hBridge9.trans hBridge8
  have hInt11 : (1334189503137345729093428043074180111184313357827845985496884780407958489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100877950091632446206729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1468779805247614782561443747430579618072994730472188311442800939154466355600157157982490944472481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16165730088008578039383159278544208169894799575216045207935495129 : Int) * (2528512516344468140809 : Int) * (1468779805247614782561443747430579618072994730472188311442800939154466355600157157982490944472481 : Int) = (40875250863376050076179485977890663874753296281643983727079076001616768384285505619361 : Int) * 1334189503137345729093428043074180111184313357827845985496884780407958489 * 1100877950091632446206729 := rfl
  have hBridge15 : (q11EdgeS003G036082F01LogP3 * (q11EdgeS003G036082F01LogY ^ 2)) = N3.frac (40875250863376050076179485977890663874753296281643983727079076001616768384285505619361) (1468779805247614782561443747430579618072994730472188311442800939154466355600157157982490944472481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1468779805247614782561443747430579618072994730472188311442800939154466355600157157982490944472481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1468779805247614782561443747430579618072994730472188311442800939154466355600157157982490944472481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40875250863376050076179485977890663874753296281643983727079076001616768384285505619361 : Int) * 1468779805247614782561443747430579618072994730472188311442800939154466355600157157982490944472481 = (40875250863376050076179485977890663874753296281643983727079076001616768384285505619361 : Int) * 1468779805247614782561443747430579618072994730472188311442800939154466355600157157982490944472481 := rfl
  have hBridge19 : (q11EdgeS003G036082F01LogP3 * (q11EdgeS003G036082F01LogY ^ 2)) = q11EdgeS003G036082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082F01LogY ^ 2) 3 q11EdgeS003G036082F01LogP3 q11EdgeS003G036082F01LogP4 q11EdgeS003G036082F01LogP3_exact hBridge19
theorem q11EdgeS003G036082F01LogP5_exact : (q11EdgeS003G036082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G036082F01LogP5 := by
  have hBridge1 : q11EdgeS003G036082F01LogP5 = N3.frac (103353583416766370302271203796302673239452048324808081913702007700310414873541536359396219394823805704603049) (1616947301136981290709819900262591649508596319307375807878001717740342311479151751096402640441637674221375984178377524649) := rfl
  have hBridge2 : q11EdgeS003G036082F01LogP4 = N3.frac (40875250863376050076179485977890663874753296281643983727079076001616768384285505619361) (1468779805247614782561443747430579618072994730472188311442800939154466355600157157982490944472481) := rfl
  have hBridge3 : q11EdgeS003G036082F01LogY = N3.frac (-50284316803) (1049227310973) := rfl
  have hInt4 : (1049227310973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1049227310973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100877950091632446206729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50284316803 : Int) * (-50284316803 : Int) * (1100877950091632446206729 : Int) = (2528512516344468140809 : Int) * 1049227310973 * 1049227310973 := rfl
  have hBridge8 : (q11EdgeS003G036082F01LogY * q11EdgeS003G036082F01LogY) = N3.frac (2528512516344468140809) (1100877950091632446206729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082F01LogY ^ 2) = (q11EdgeS003G036082F01LogY * q11EdgeS003G036082F01LogY) := pow_two q11EdgeS003G036082F01LogY
  have hBridge10 : (q11EdgeS003G036082F01LogY ^ 2) = N3.frac (2528512516344468140809) (1100877950091632446206729) := hBridge9.trans hBridge8
  have hInt11 : (1468779805247614782561443747430579618072994730472188311442800939154466355600157157982490944472481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100877950091632446206729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1616947301136981290709819900262591649508596319307375807878001717740342311479151751096402640441637674221375984178377524649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40875250863376050076179485977890663874753296281643983727079076001616768384285505619361 : Int) * (2528512516344468140809 : Int) * (1616947301136981290709819900262591649508596319307375807878001717740342311479151751096402640441637674221375984178377524649 : Int) = (103353583416766370302271203796302673239452048324808081913702007700310414873541536359396219394823805704603049 : Int) * 1468779805247614782561443747430579618072994730472188311442800939154466355600157157982490944472481 * 1100877950091632446206729 := rfl
  have hBridge15 : (q11EdgeS003G036082F01LogP4 * (q11EdgeS003G036082F01LogY ^ 2)) = N3.frac (103353583416766370302271203796302673239452048324808081913702007700310414873541536359396219394823805704603049) (1616947301136981290709819900262591649508596319307375807878001717740342311479151751096402640441637674221375984178377524649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1616947301136981290709819900262591649508596319307375807878001717740342311479151751096402640441637674221375984178377524649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1616947301136981290709819900262591649508596319307375807878001717740342311479151751096402640441637674221375984178377524649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (103353583416766370302271203796302673239452048324808081913702007700310414873541536359396219394823805704603049 : Int) * 1616947301136981290709819900262591649508596319307375807878001717740342311479151751096402640441637674221375984178377524649 = (103353583416766370302271203796302673239452048324808081913702007700310414873541536359396219394823805704603049 : Int) * 1616947301136981290709819900262591649508596319307375807878001717740342311479151751096402640441637674221375984178377524649 := rfl
  have hBridge19 : (q11EdgeS003G036082F01LogP4 * (q11EdgeS003G036082F01LogY ^ 2)) = q11EdgeS003G036082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082F01LogY ^ 2) 4 q11EdgeS003G036082F01LogP4 q11EdgeS003G036082F01LogP5 q11EdgeS003G036082F01LogP4_exact hBridge19
theorem q11EdgeS003G036082F01LogP6_exact : (q11EdgeS003G036082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G036082F01LogP6 := by
  have hBridge1 : q11EdgeS003G036082F01LogP6 = N3.frac (261330829278345828282704847402076616732023493770144752773102221293113570467878862194270728818052628471559431677459744542382726641) (1780061630281877469095530652011011235725829696681681987132322860733648536534990623470789769851897295536530241432039825331698458278224968747163121) := rfl
  have hBridge2 : q11EdgeS003G036082F01LogP5 = N3.frac (103353583416766370302271203796302673239452048324808081913702007700310414873541536359396219394823805704603049) (1616947301136981290709819900262591649508596319307375807878001717740342311479151751096402640441637674221375984178377524649) := rfl
  have hBridge3 : q11EdgeS003G036082F01LogY = N3.frac (-50284316803) (1049227310973) := rfl
  have hInt4 : (1049227310973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1049227310973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100877950091632446206729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50284316803 : Int) * (-50284316803 : Int) * (1100877950091632446206729 : Int) = (2528512516344468140809 : Int) * 1049227310973 * 1049227310973 := rfl
  have hBridge8 : (q11EdgeS003G036082F01LogY * q11EdgeS003G036082F01LogY) = N3.frac (2528512516344468140809) (1100877950091632446206729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082F01LogY ^ 2) = (q11EdgeS003G036082F01LogY * q11EdgeS003G036082F01LogY) := pow_two q11EdgeS003G036082F01LogY
  have hBridge10 : (q11EdgeS003G036082F01LogY ^ 2) = N3.frac (2528512516344468140809) (1100877950091632446206729) := hBridge9.trans hBridge8
  have hInt11 : (1616947301136981290709819900262591649508596319307375807878001717740342311479151751096402640441637674221375984178377524649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100877950091632446206729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1780061630281877469095530652011011235725829696681681987132322860733648536534990623470789769851897295536530241432039825331698458278224968747163121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (103353583416766370302271203796302673239452048324808081913702007700310414873541536359396219394823805704603049 : Int) * (2528512516344468140809 : Int) * (1780061630281877469095530652011011235725829696681681987132322860733648536534990623470789769851897295536530241432039825331698458278224968747163121 : Int) = (261330829278345828282704847402076616732023493770144752773102221293113570467878862194270728818052628471559431677459744542382726641 : Int) * 1616947301136981290709819900262591649508596319307375807878001717740342311479151751096402640441637674221375984178377524649 * 1100877950091632446206729 := rfl
  have hBridge15 : (q11EdgeS003G036082F01LogP5 * (q11EdgeS003G036082F01LogY ^ 2)) = N3.frac (261330829278345828282704847402076616732023493770144752773102221293113570467878862194270728818052628471559431677459744542382726641) (1780061630281877469095530652011011235725829696681681987132322860733648536534990623470789769851897295536530241432039825331698458278224968747163121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1780061630281877469095530652011011235725829696681681987132322860733648536534990623470789769851897295536530241432039825331698458278224968747163121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1780061630281877469095530652011011235725829696681681987132322860733648536534990623470789769851897295536530241432039825331698458278224968747163121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (261330829278345828282704847402076616732023493770144752773102221293113570467878862194270728818052628471559431677459744542382726641 : Int) * 1780061630281877469095530652011011235725829696681681987132322860733648536534990623470789769851897295536530241432039825331698458278224968747163121 = (261330829278345828282704847402076616732023493770144752773102221293113570467878862194270728818052628471559431677459744542382726641 : Int) * 1780061630281877469095530652011011235725829696681681987132322860733648536534990623470789769851897295536530241432039825331698458278224968747163121 := rfl
  have hBridge19 : (q11EdgeS003G036082F01LogP5 * (q11EdgeS003G036082F01LogY ^ 2)) = q11EdgeS003G036082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082F01LogY ^ 2) 5 q11EdgeS003G036082F01LogP5 q11EdgeS003G036082F01LogP6 q11EdgeS003G036082F01LogP5_exact hBridge19
def q11EdgeS003G036082F01LogPositive : QI := ⟨((2943024347143 : Rat) / 1099511627776), ((2943024347145 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G036082F01LogPositive_exact : logPos q11EdgeS003G036082F01LogArgument q11EdgeS003G036082F01LogK = q11EdgeS003G036082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G036082F01LogArgument q11EdgeS003G036082F01LogK q11EdgeS003G036082F01LogDown q11EdgeS003G036082F01LogUp q11EdgeS003G036082F01LogY q11EdgeS003G036082F01LogH0 q11EdgeS003G036082F01LogP6 q11EdgeS003G036082F01LogPositive
    q11EdgeS003G036082F01LogDown_exact q11EdgeS003G036082F01LogUp_exact q11EdgeS003G036082F01LogY_exact q11EdgeS003G036082F01LogH0_exact q11EdgeS003G036082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082F01LogDown = N3.frac (499471497085) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G036082F01LogUp = N3.frac (998942994171) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G036082F01LogY = N3.frac (-50284316803) (1049227310973) := rfl
  have hBridge7 : q11EdgeS003G036082F01LogH0 = N3.frac (29666760798451897250555617044076832811375243820837042917560545235613377058892364672415108744406422543644043137954405029948) (29644033854177990329680031504814180240990932520635223144430031491906275710451115436767381741430024027391893043270254618565) := rfl
  have hBridge8 : q11EdgeS003G036082F01LogP6 = N3.frac (261330829278345828282704847402076616732023493770144752773102221293113570467878862194270728818052628471559431677459744542382726641) (1780061630281877469095530652011011235725829696681681987132322860733648536534990623470789769851897295536530241432039825331698458278224968747163121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (499471497085 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 499471497084 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G036082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1049227310973 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1049227310972 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-50284316803 : Int) * 1 < (0 : Int) * 1049227310973 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50284316802 rfl
  have hBridge16 : q11EdgeS003G036082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G036082F01LogY) = N3.frac (50284316803) (1049227310973) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-50284316803) (1049227310973))
  have hInt18 : (1049227310973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (29644033854177990329680031504814180240990932520635223144430031491906275710451115436767381741430024027391893043270254618565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31103329927211749994931377207290105038294265237501792013658135544998529077419769002487850360278402097907175632250474787553988754013745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-50284316803 : Int) * (29666760798451897250555617044076832811375243820837042917560545235613377058892364672415108744406422543644043137954405029948 : Int) * (31103329927211749994931377207290105038294265237501792013658135544998529077419769002487850360278402097907175632250474787553988754013745 : Int) = (-1491772798508176433303343315215505875760057902398338038704321868560995330054036053465526643227428105372478159212697535895281934616244 : Int) * 1049227310973 * 29644033854177990329680031504814180240990932520635223144430031491906275710451115436767381741430024027391893043270254618565 := rfl
  have hBridge22 : (q11EdgeS003G036082F01LogY * q11EdgeS003G036082F01LogH0) = N3.frac (-1491772798508176433303343315215505875760057902398338038704321868560995330054036053465526643227428105372478159212697535895281934616244) (31103329927211749994931377207290105038294265237501792013658135544998529077419769002487850360278402097907175632250474787553988754013745) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (31103329927211749994931377207290105038294265237501792013658135544998529077419769002487850360278402097907175632250474787553988754013745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31103329927211749994931377207290105038294265237501792013658135544998529077419769002487850360278402097907175632250474787553988754013745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1491772798508176433303343315215505875760057902398338038704321868560995330054036053465526643227428105372478159212697535895281934616244 : Int) * (31103329927211749994931377207290105038294265237501792013658135544998529077419769002487850360278402097907175632250474787553988754013745 : Int) = (-2983545597016352866606686630431011751520115804796676077408643737121990660108072106931053286454856210744956318425395071790563869232488 : Int) * 1 * 31103329927211749994931377207290105038294265237501792013658135544998529077419769002487850360278402097907175632250474787553988754013745 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G036082F01LogY * q11EdgeS003G036082F01LogH0)) = N3.frac (-2983545597016352866606686630431011751520115804796676077408643737121990660108072106931053286454856210744956318425395071790563869232488) (31103329927211749994931377207290105038294265237501792013658135544998529077419769002487850360278402097907175632250474787553988754013745) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1049227310973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1780061630281877469095530652011011235725829696681681987132322860733648536534990623470789769851897295536530241432039825331698458278224968747163121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1867689277706868804912978536462010733647102122528669412505578302698820823967884958788025490434303743857964700508433618659022581158151815438132926169024226733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50284316803 : Int) * (261330829278345828282704847402076616732023493770144752773102221293113570467878862194270728818052628471559431677459744542382726641 : Int) * (1867689277706868804912978536462010733647102122528669412505578302698820823967884958788025490434303743857964700508433618659022581158151815438132926169024226733 : Int) = (13140842209823049497160967992509792115831479915976855611610784872605935099665285642003889059436660115590752137912019508848623286890992048723 : Int) * 1049227310973 * 1780061630281877469095530652011011235725829696681681987132322860733648536534990623470789769851897295536530241432039825331698458278224968747163121 := rfl
  have hBridge32 : ((-q11EdgeS003G036082F01LogY) * q11EdgeS003G036082F01LogP6) = N3.frac (13140842209823049497160967992509792115831479915976855611610784872605935099665285642003889059436660115590752137912019508848623286890992048723) (1867689277706868804912978536462010733647102122528669412505578302698820823967884958788025490434303743857964700508433618659022581158151815438132926169024226733) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1049227310973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1049227310973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1100877950091632446206729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-50284316803 : Int) * (-50284316803 : Int) * (1100877950091632446206729 : Int) = (2528512516344468140809 : Int) * 1049227310973 * 1049227310973 := rfl
  have hBridge37 : (q11EdgeS003G036082F01LogY * q11EdgeS003G036082F01LogY) = N3.frac (2528512516344468140809) (1100877950091632446206729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G036082F01LogY ^ 2) = (q11EdgeS003G036082F01LogY * q11EdgeS003G036082F01LogY) := pow_two q11EdgeS003G036082F01LogY
  have hBridge39 : (q11EdgeS003G036082F01LogY ^ 2) = N3.frac (2528512516344468140809) (1100877950091632446206729) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1100877950091632446206729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1100877950091632446206729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1100877950091632446206729 - (2528512516344468140809 : Int) * 1) * (1100877950091632446206729 : Int) = (1098349437575287978065920 : Int) * 1 * 1100877950091632446206729 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G036082F01LogY ^ 2)) = N3.frac (1098349437575287978065920) (1100877950091632446206729) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1867689277706868804912978536462010733647102122528669412505578302698820823967884958788025490434303743857964700508433618659022581158151815438132926169024226733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1100877950091632446206729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1863399541760271729363299855481223634535515860163522655616088899073938793917342298051013242509301110007514424890979494182994894699556001734823491850301603840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1098349437575287978065920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (13140842209823049497160967992509792115831479915976855611610784872605935099665285642003889059436660115590752137912019508848623286890992048723 : Int) * 1100877950091632446206729 * (1863399541760271729363299855481223634535515860163522655616088899073938793917342298051013242509301110007514424890979494182994894699556001734823491850301603840 : Int) = (13140842209823049497160967992509792115831479915976855611610784872605935099665285642003889059436660115590752137912019508848623286890992048723 : Int) * 1867689277706868804912978536462010733647102122528669412505578302698820823967884958788025490434303743857964700508433618659022581158151815438132926169024226733 * (1098349437575287978065920 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G036082F01LogY) * q11EdgeS003G036082F01LogP6) / ((1 : Rat) - (q11EdgeS003G036082F01LogY ^ 2))) = N3.frac (13140842209823049497160967992509792115831479915976855611610784872605935099665285642003889059436660115590752137912019508848623286890992048723) (1863399541760271729363299855481223634535515860163522655616088899073938793917342298051013242509301110007514424890979494182994894699556001734823491850301603840) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1863399541760271729363299855481223634535515860163522655616088899073938793917342298051013242509301110007514424890979494182994894699556001734823491850301603840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (931699770880135864681649927740611817267757930081761327808044449536969396958671149025506621254650555003757212445489747091497447349778000867411745925150801920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (13140842209823049497160967992509792115831479915976855611610784872605935099665285642003889059436660115590752137912019508848623286890992048723 : Int) * (931699770880135864681649927740611817267757930081761327808044449536969396958671149025506621254650555003757212445489747091497447349778000867411745925150801920 : Int) = (13140842209823049497160967992509792115831479915976855611610784872605935099665285642003889059436660115590752137912019508848623286890992048723 : Int) * 1 * 1863399541760271729363299855481223634535515860163522655616088899073938793917342298051013242509301110007514424890979494182994894699556001734823491850301603840 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G036082F01LogY) * q11EdgeS003G036082F01LogP6) / ((1 : Rat) - (q11EdgeS003G036082F01LogY ^ 2)))) = N3.frac (13140842209823049497160967992509792115831479915976855611610784872605935099665285642003889059436660115590752137912019508848623286890992048723) (931699770880135864681649927740611817267757930081761327808044449536969396958671149025506621254650555003757212445489747091497447349778000867411745925150801920) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS003G036082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS003G036082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G036082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G036082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((998942994171 : Int) * 549755813888 - (499471497085 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G036082F01LogUp - q11EdgeS003G036082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (998942994170 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (499471497085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (998942994170 : Int) = (1 : Int) * 1099511627776 * (499471497085 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G036082F01LogUp - q11EdgeS003G036082F01LogDown) / q11EdgeS003G036082F01LogDown) = N3.frac (1) (998942994170) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (31103329927211749994931377207290105038294265237501792013658135544998529077419769002487850360278402097907175632250474787553988754013745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (931699770880135864681649927740611817267757930081761327808044449536969396958671149025506621254650555003757212445489747091497447349778000867411745925150801920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (931699770880135864681649927740611817267757930081761327808044449536969396958671149025506621254650555003757212445489747091497447349778000867411745925150801920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2983545597016352866606686630431011751520115804796676077408643737121990660108072106931053286454856210744956318425395071790563869232488 : Int) * 931699770880135864681649927740611817267757930081761327808044449536969396958671149025506621254650555003757212445489747091497447349778000867411745925150801920 - (13140842209823049497160967992509792115831479915976855611610784872605935099665285642003889059436660115590752137912019508848623286890992048723 : Int) * 31103329927211749994931377207290105038294265237501792013658135544998529077419769002487850360278402097907175632250474787553988754013745) * (931699770880135864681649927740611817267757930081761327808044449536969396958671149025506621254650555003757212445489747091497447349778000867411745925150801920 : Int) = (-89372062594449230362818741467303441119772698602814548870225755517231106086866982582553259570292385336201064163990224294606254354643286699140679718875765331 : Int) * 31103329927211749994931377207290105038294265237501792013658135544998529077419769002487850360278402097907175632250474787553988754013745 * 931699770880135864681649927740611817267757930081761327808044449536969396958671149025506621254650555003757212445489747091497447349778000867411745925150801920 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G036082F01LogY * q11EdgeS003G036082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G036082F01LogY) * q11EdgeS003G036082F01LogP6) / ((1 : Rat) - (q11EdgeS003G036082F01LogY ^ 2))))) = N3.frac (-89372062594449230362818741467303441119772698602814548870225755517231106086866982582553259570292385336201064163990224294606254354643286699140679718875765331) (931699770880135864681649927740611817267757930081761327808044449536969396958671149025506621254650555003757212445489747091497447349778000867411745925150801920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G036082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (931699770880135864681649927740611817267757930081761327808044449536969396958671149025506621254650555003757212445489747091497447349778000867411745925150801920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (88853814208997332065739624761639768339896958358932621746830410913178386398188700583029424787011199474693032497929548939847702727296638571492361633792000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-89372062594449230362818741467303441119772698602814548870225755517231106086866982582553259570292385336201064163990224294606254354643286699140679718875765331 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 931699770880135864681649927740611817267757930081761327808044449536969396958671149025506621254650555003757212445489747091497447349778000867411745925150801920) * (88853814208997332065739624761639768339896958358932621746830410913178386398188700583029424787011199474693032497929548939847702727296638571492361633792000000000000000000000 : Int) = (237831899133797035796916291413096734361523099992747411454442005706678421937619975742048020554982841802923762871568365387751866798509936225370767585425717375501762505905181 : Int) * 931699770880135864681649927740611817267757930081761327808044449536969396958671149025506621254650555003757212445489747091497447349778000867411745925150801920 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G036082F01LogY * q11EdgeS003G036082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G036082F01LogY) * q11EdgeS003G036082F01LogP6) / ((1 : Rat) - (q11EdgeS003G036082F01LogY ^ 2))))) + ((q11EdgeS003G036082F01LogK : Rat) * L2.lo)) = N3.frac (237831899133797035796916291413096734361523099992747411454442005706678421937619975742048020554982841802923762871568365387751866798509936225370767585425717375501762505905181) (88853814208997332065739624761639768339896958358932621746830410913178386398188700583029424787011199474693032497929548939847702727296638571492361633792000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (31103329927211749994931377207290105038294265237501792013658135544998529077419769002487850360278402097907175632250474787553988754013745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (931699770880135864681649927740611817267757930081761327808044449536969396958671149025506621254650555003757212445489747091497447349778000867411745925150801920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (186339954176027172936329985548122363453551586016352265561608889907393879391734229805101324250930111000751442489097949418299489469955600173482349185030160384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2983545597016352866606686630431011751520115804796676077408643737121990660108072106931053286454856210744956318425395071790563869232488 : Int) * 931699770880135864681649927740611817267757930081761327808044449536969396958671149025506621254650555003757212445489747091497447349778000867411745925150801920 + (13140842209823049497160967992509792115831479915976855611610784872605935099665285642003889059436660115590752137912019508848623286890992048723 : Int) * 31103329927211749994931377207290105038294265237501792013658135544998529077419769002487850360278402097907175632250474787553988754013745) * (186339954176027172936329985548122363453551586016352265561608889907393879391734229805101324250930111000751442489097949418299489469955600173482349185030160384 : Int) = (-17874412518889840816226864364240889359567342716646063441453184712703976573059447474136612047944220265684589058133998622620395706120853800378821187378333577 : Int) * 31103329927211749994931377207290105038294265237501792013658135544998529077419769002487850360278402097907175632250474787553988754013745 * 931699770880135864681649927740611817267757930081761327808044449536969396958671149025506621254650555003757212445489747091497447349778000867411745925150801920 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G036082F01LogY * q11EdgeS003G036082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G036082F01LogY) * q11EdgeS003G036082F01LogP6) / ((1 : Rat) - (q11EdgeS003G036082F01LogY ^ 2))))) = N3.frac (-17874412518889840816226864364240889359567342716646063441453184712703976573059447474136612047944220265684589058133998622620395706120853800378821187378333577) (186339954176027172936329985548122363453551586016352265561608889907393879391734229805101324250930111000751442489097949418299489469955600173482349185030160384) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (186339954176027172936329985548122363453551586016352265561608889907393879391734229805101324250930111000751442489097949418299489469955600173482349185030160384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (998942994170 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (931699770880135864681649927740611817267757930081761327808044449536969396958671149025506621254650555003757212445489747091497447349778000867411745925150801920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-17874412518889840816226864364240889359567342716646063441453184712703976573059447474136612047944220265684589058133998622620395706120853800378821187378333577 : Int) * 998942994170 + (1 : Int) * 186339954176027172936329985548122363453551586016352265561608889907393879391734229805101324250930111000751442489097949418299489469955600173482349185030160384) * (931699770880135864681649927740611817267757930081761327808044449536969396958671149025506621254650555003757212445489747091497447349778000867411745925150801920 : Int) = (-89372062593516518456110979089369158844129304264198145942199428475065675953366330708825619937667447033605868546764370240310166489809387166610271823661819309 : Int) * 186339954176027172936329985548122363453551586016352265561608889907393879391734229805101324250930111000751442489097949418299489469955600173482349185030160384 * 998942994170 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G036082F01LogY * q11EdgeS003G036082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G036082F01LogY) * q11EdgeS003G036082F01LogP6) / ((1 : Rat) - (q11EdgeS003G036082F01LogY ^ 2))))) + ((q11EdgeS003G036082F01LogUp - q11EdgeS003G036082F01LogDown) / q11EdgeS003G036082F01LogDown)) = N3.frac (-89372062593516518456110979089369158844129304264198145942199428475065675953366330708825619937667447033605868546764370240310166489809387166610271823661819309) (931699770880135864681649927740611817267757930081761327808044449536969396958671149025506621254650555003757212445489747091497447349778000867411745925150801920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G036082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (931699770880135864681649927740611817267757930081761327808044449536969396958671149025506621254650555003757212445489747091497447349778000867411745925150801920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (88853814208997332065739624761639768339896958358932621746830410913178386398188700583029424787011199474693032497929548939847702727296638571492361633792000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-89372062593516518456110979089369158844129304264198145942199428475065675953366330708825619937667447033605868546764370240310166489809387166610271823661819309 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 931699770880135864681649927740611817267757930081761327808044449536969396958671149025506621254650555003757212445489747091497447349778000867411745925150801920) * (88853814208997332065739624761639768339896958358932621746830410913178386398188700583029424787011199474693032497929548939847702727296638571492361633792000000000000000000000 : Int) = (237831899133885986136275056200909427550607152464821810467684475376258163934836470270997330592639589897358236109773746425875104095054569949668901214710867715149975604784099 : Int) * 931699770880135864681649927740611817267757930081761327808044449536969396958671149025506621254650555003757212445489747091497447349778000867411745925150801920 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G036082F01LogY * q11EdgeS003G036082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G036082F01LogY) * q11EdgeS003G036082F01LogP6) / ((1 : Rat) - (q11EdgeS003G036082F01LogY ^ 2))))) + ((q11EdgeS003G036082F01LogUp - q11EdgeS003G036082F01LogDown) / q11EdgeS003G036082F01LogDown)) + ((q11EdgeS003G036082F01LogK : Rat) * L2.hi)) = N3.frac (237831899133885986136275056200909427550607152464821810467684475376258163934836470270997330592639589897358236109773746425875104095054569949668901214710867715149975604784099) (88853814208997332065739624761639768339896958358932621746830410913178386398188700583029424787011199474693032497929548939847702727296638571492361633792000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (88853814208997332065739624761639768339896958358932621746830410913178386398188700583029424787011199474693032497929548939847702727296638571492361633792000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2943024347143 : Int) * 88853814208997332065739624761639768339896958358932621746830410913178386398188700583029424787011199474693032497929548939847702727296638571492361633792000000000000000000000 ≤ (237831899133797035796916291413096734361523099992747411454442005706678421937619975742048020554982841802923762871568365387751866798509936225370767585425717375501762505905181 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58833085269034211276485434117128941462184383893023053045029814179995688343176219415434138245198593399172189650839379961859493302622128476045998014213517624770373621907456 rfl
  have hInt115 : (237831899133797035796916291413096734361523099992747411454442005706678421937619975742048020554982841802923762871568365387751866798509936225370767585425717375501762505905181 : Int) * 1099511627776 < ((2943024347143 : Int)+1) * 88853814208997332065739624761639768339896958358932621746830410913178386398188700583029424787011199474693032497929548939847702727296638571492361633792000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30020728939963120789254190644510826877712574465909568701800596733182698055012481167595286541812606075520842847090168977988209424674510095446363619578482375229626378092543 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G036082F01LogY * q11EdgeS003G036082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G036082F01LogY) * q11EdgeS003G036082F01LogP6) / ((1 : Rat) - (q11EdgeS003G036082F01LogY ^ 2))))) + ((q11EdgeS003G036082F01LogK : Rat) * L2.lo))) = N3.frac (2943024347143) 1099511627776 := root129_rdn_cert (2943024347143 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (88853814208997332065739624761639768339896958358932621746830410913178386398188700583029424787011199474693032497929548939847702727296638571492361633792000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2943024347145 : Int)-1) * 88853814208997332065739624761639768339896958358932621746830410913178386398188700583029424787011199474693032497929548939847702727296638571492361633792000000000000000000000 < (237831899133885986136275056200909427550607152464821810467684475376258163934836470270997330592639589897358236109773746425875104095054569949668901214710867715149975604784099 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67781203479619951111391344279764261175406667961246437472130396460434462546641753328471667520621230232787455382115183036515637016071599758635829591907573182854744531533823 rfl
  have hInt119 : (237831899133885986136275056200909427550607152464821810467684475376258163934836470270997330592639589897358236109773746425875104095054569949668901214710867715149975604784099 : Int) * 1099511627776 ≤ (2943024347145 : Int) * 88853814208997332065739624761639768339896958358932621746830410913178386398188700583029424787011199474693032497929548939847702727296638571492361633792000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21072610729377380954348280481875507164490290397686184274700014452743923851546947254557757266389969241905577115814365903332065711225038812856532041884426817145255468466176 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G036082F01LogY * q11EdgeS003G036082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G036082F01LogY) * q11EdgeS003G036082F01LogP6) / ((1 : Rat) - (q11EdgeS003G036082F01LogY ^ 2))))) + ((q11EdgeS003G036082F01LogUp - q11EdgeS003G036082F01LogDown) / q11EdgeS003G036082F01LogDown)) + ((q11EdgeS003G036082F01LogK : Rat) * L2.hi))) = N3.frac (2943024347145) 1099511627776 := root129_rup_cert (2943024347145 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G036082F01LogPositive.lo = N3.frac (2943024347143) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G036082F01LogPositive.hi = N3.frac (2943024347145) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2943024347143 : Int) * 1099511627776 = (2943024347143 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G036082F01LogY * q11EdgeS003G036082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G036082F01LogY) * q11EdgeS003G036082F01LogP6) / ((1 : Rat) - (q11EdgeS003G036082F01LogY ^ 2))))) + ((q11EdgeS003G036082F01LogK : Rat) * L2.lo))) = q11EdgeS003G036082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2943024347145 : Int) * 1099511627776 = (2943024347145 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G036082F01LogY * q11EdgeS003G036082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G036082F01LogY) * q11EdgeS003G036082F01LogP6) / ((1 : Rat) - (q11EdgeS003G036082F01LogY ^ 2))))) + ((q11EdgeS003G036082F01LogUp - q11EdgeS003G036082F01LogDown) / q11EdgeS003G036082F01LogDown)) + ((q11EdgeS003G036082F01LogK : Rat) * L2.hi))) = q11EdgeS003G036082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G036082F01LogValue : QI := ⟨((2943024347143 : Rat) / 1099511627776), ((2943024347145 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G036082F01LogValue_exact : logI q11EdgeS003G036082F01LogArgument = q11EdgeS003G036082F01LogValue := by
  refine q11LogI082_exact q11EdgeS003G036082F01LogArgument q11EdgeS003G036082F01LogK q11EdgeS003G036082F01LogPositive q11EdgeS003G036082F01LogValue q11EdgeS003G036082F01LogK_exact q11EdgeS003G036082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082F01LogArgument = N3.frac (98169663459910259902319577667468435280201) (6753306188322459053755329023280025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6753306188322459053755329023280025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6753306188322459053755329023280024999999 rfl
  have hInt7 : (0 : Int) * 6753306188322459053755329023280025000000 < (98169663459910259902319577667468435280201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98169663459910259902319577667468435280200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G036082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G036082F01LogPositive.lo = N3.frac (2943024347143) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G036082F01LogPositive.hi = N3.frac (2943024347145) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G036082F01LogValue.lo = N3.frac (2943024347143) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G036082F01LogValue.hi = N3.frac (2943024347145) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2943024347143 : Int) * 1099511627776 = (2943024347143 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G036082F01LogPositive.lo = q11EdgeS003G036082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2943024347145 : Int) * 1099511627776 = (2943024347145 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G036082F01LogPositive.hi = q11EdgeS003G036082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G036082F01AtanMagnitude : Rat := ((310658916977906021149 : Rat) / 40751696431250000000)
def q11EdgeS003G036082F01AtanReduced : Rat := ((40751696431250000000 : Rat) / 310658916977906021149)
def q11EdgeS003G036082F01AtanRatio : Rat := ((-147652131252906021149 : Rat) / 1283387364342874084596)
def q11EdgeS003G036082F01AtanDown : Rat := ((-31624363713 : Rat) / 274877906944)
def q11EdgeS003G036082F01AtanUp : Rat := ((-126497454851 : Rat) / 1099511627776)
def q11EdgeS003G036082F01AtanIndex : Nat := 1
theorem q11EdgeS003G036082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G036082F01AtanArgument = q11EdgeS003G036082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G036082F01AtanArgument = N3.frac (310658916977906021149) (40751696431250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (40751696431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40751696431249999999 rfl
  have hInt5 : (0 : Int) * 40751696431250000000 ≤ (310658916977906021149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 310658916977906021149 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G036082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G036082F01AtanMagnitude = N3.frac (310658916977906021149) (40751696431250000000) := rfl
  have hInt8 : (40751696431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (40751696431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (310658916977906021149 : Int) * 40751696431250000000 = (310658916977906021149 : Int) * 40751696431250000000 := rfl
  have hBridge11 : q11EdgeS003G036082F01AtanArgument = q11EdgeS003G036082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G036082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G036082F01AtanMagnitude = q11EdgeS003G036082F01AtanReduced := by
  have hBridge1 : q11EdgeS003G036082F01AtanMagnitude = N3.frac (310658916977906021149) (40751696431250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (40751696431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40751696431249999999 rfl
  have hInt5 : (1 : Int) * 40751696431250000000 < (310658916977906021149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 269907220546656021148 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G036082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (40751696431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (310658916977906021149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (310658916977906021149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 40751696431250000000 * (310658916977906021149 : Int) = (40751696431250000000 : Int) * 1 * (310658916977906021149 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G036082F01AtanMagnitude) = N3.frac (40751696431250000000) (310658916977906021149) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G036082F01AtanReduced = N3.frac (40751696431250000000) (310658916977906021149) := rfl
  have hInt14 : (310658916977906021149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (310658916977906021149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (40751696431250000000 : Int) * 310658916977906021149 = (40751696431250000000 : Int) * 310658916977906021149 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G036082F01AtanMagnitude) = q11EdgeS003G036082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G036082F01AtanIndex_exact : atIdx q11EdgeS003G036082F01AtanReduced = q11EdgeS003G036082F01AtanIndex := by
  have hBridge1 : q11EdgeS003G036082F01AtanReduced = N3.frac (40751696431250000000) (310658916977906021149) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (310658916977906021149 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 310658916977906021148 rfl
  have hInt12 : (1 : Int) * 310658916977906021149 ≤ (40751696431250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15354654472093978851 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G036082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (310658916977906021149 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 310658916977906021148 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (40751696431250000000 : Int) * 8 < (3 : Int) * 310658916977906021149 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 605963179483718063446 rfl
  have hBridge25 : q11EdgeS003G036082F01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G036082F01AtanIndex]
theorem q11EdgeS003G036082F01AtanRatio_exact : (q11EdgeS003G036082F01AtanReduced - (q11EdgeS003G036082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G036082F01AtanReduced * ((q11EdgeS003G036082F01AtanIndex : Rat) / 4)) = q11EdgeS003G036082F01AtanRatio := by
  have hBridge1 : q11EdgeS003G036082F01AtanReduced = N3.frac (40751696431250000000) (310658916977906021149) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G036082F01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G036082F01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G036082F01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G036082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (310658916977906021149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1242635667911624084596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((40751696431250000000 : Int) * 4 - (1 : Int) * 310658916977906021149) * (1242635667911624084596 : Int) = (-147652131252906021149 : Int) * 310658916977906021149 * 4 := rfl
  have hBridge16 : (q11EdgeS003G036082F01AtanReduced - ((q11EdgeS003G036082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-147652131252906021149) (1242635667911624084596) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (310658916977906021149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (310658916977906021149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40751696431250000000 : Int) * (1 : Int) * (310658916977906021149 : Int) = (10187924107812500000 : Int) * 310658916977906021149 * 4 := rfl
  have hBridge22 : (q11EdgeS003G036082F01AtanReduced * ((q11EdgeS003G036082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (10187924107812500000) (310658916977906021149) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (310658916977906021149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (310658916977906021149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 310658916977906021149 + (10187924107812500000 : Int) * 1) * (310658916977906021149 : Int) = (320846841085718521149 : Int) * 1 * 310658916977906021149 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G036082F01AtanReduced * ((q11EdgeS003G036082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (320846841085718521149) (310658916977906021149) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1242635667911624084596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (310658916977906021149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1283387364342874084596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (320846841085718521149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-147652131252906021149 : Int) * 310658916977906021149 * (1283387364342874084596 : Int) = (-147652131252906021149 : Int) * 1242635667911624084596 * (320846841085718521149 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G036082F01AtanReduced - ((q11EdgeS003G036082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G036082F01AtanReduced * ((q11EdgeS003G036082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-147652131252906021149) (1283387364342874084596) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G036082F01AtanRatio = N3.frac (-147652131252906021149) (1283387364342874084596) := rfl
  have hInt35 : (1283387364342874084596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1283387364342874084596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-147652131252906021149 : Int) * 1283387364342874084596 = (-147652131252906021149 : Int) * 1283387364342874084596 := rfl
  have hBridge38 : ((q11EdgeS003G036082F01AtanReduced - ((q11EdgeS003G036082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G036082F01AtanReduced * ((q11EdgeS003G036082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G036082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G036082F01AtanDown_exact : rdn q11EdgeS003G036082F01AtanRatio = q11EdgeS003G036082F01AtanDown := by
  have hBridge1 : q11EdgeS003G036082F01AtanRatio = N3.frac (-147652131252906021149) (1283387364342874084596) := rfl
  have hInt2 : 0 < (1283387364342874084596 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-126497454852 : Int) * 1283387364342874084596 ≤ (-147652131252906021149 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 111687520214866825168 rfl
  have hInt4 : (-147652131252906021149 : Int) * 1099511627776 < ((-126497454852 : Int)+1) * 1283387364342874084596 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1171699844128007259427 rfl
  have hBridge5 : (rdn q11EdgeS003G036082F01AtanRatio) = N3.frac (-126497454852) 1099511627776 := root129_rdn_cert (-126497454852 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G036082F01AtanDown = N3.frac (-31624363713) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-126497454852 : Int) * 274877906944 = (-31624363713 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G036082F01AtanRatio) = q11EdgeS003G036082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G036082F01AtanUp_exact : rup q11EdgeS003G036082F01AtanRatio = q11EdgeS003G036082F01AtanUp := by
  have hBridge1 : q11EdgeS003G036082F01AtanRatio = N3.frac (-147652131252906021149) (1283387364342874084596) := rfl
  have hInt2 : 0 < (1283387364342874084596 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-126497454851 : Int)-1) * 1283387364342874084596 < (-147652131252906021149 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 111687520214866825167 rfl
  have hInt4 : (-147652131252906021149 : Int) * 1099511627776 ≤ (-126497454851 : Int) * 1283387364342874084596 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1171699844128007259428 rfl
  have hBridge5 : (rup q11EdgeS003G036082F01AtanRatio) = N3.frac (-126497454851) 1099511627776 := root129_rup_cert (-126497454851 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G036082F01AtanUp = N3.frac (-126497454851) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-126497454851 : Int) * 1099511627776 = (-126497454851 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G036082F01AtanRatio) = q11EdgeS003G036082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G036082F01AtanH0 : Rat := ((943960550799701272771885571124194143702931703515283145136302963520964935154701596685908150953228475927575125167162717 : Rat) / (385 * 2 ^ 380))
def q11EdgeS003G036082F01AtanH1 : Rat := ((12449420227181607725848801616112256648073313557122827468144661996589464699895327147045202536041 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS003G036082F01AtanH2 : Rat := ((32903826118580984039748335940717499809005341762345965708600222347277917 : Rat) / (385 * 2 ^ 228))
def q11EdgeS003G036082F01AtanH3 : Rat := ((62159395493930080299246125446689534234831060231 : Rat) / (77 * 2 ^ 152))
def q11EdgeS003G036082F01AtanH4 : Rat := ((822135597562788557293175 : Rat) / (99 * 2 ^ 76))
def q11EdgeS003G036082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G036082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G036082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G036082F01AtanP1 : Rat := ((1000100380252111146369 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G036082F01AtanP2 : Rat := ((1000200770580417306635305070563491341884161 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G036082F01AtanP3 : Rat := ((1000301170985929931794731299164708656692859571082601934113761409 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G036082F01AtanP4 : Rat := ((1000401581469660574372800731366798499574557791913082096498276164370952416881542673921 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G036082F01AtanP5 : Rat := ((1000502002032620888434932948302662874366030271977405255384571146288522257517058330758965101579416870142849 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G036082F01AtanP6 : Rat := ((1000602432675822629596637667188919695527592484127862863304087144941276141027507639043804089836597677591525258808871670177665281 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G036082F01AtanH6_exact : hsum (-q11EdgeS003G036082F01AtanDown ^ 2) 6 0 = q11EdgeS003G036082F01AtanH6 := by
  have hBridge1 : q11EdgeS003G036082F01AtanDown = N3.frac (-31624363713) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31624363713 : Int) * (-31624363713 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1000100380252111146369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G036082F01AtanDown * q11EdgeS003G036082F01AtanDown) = N3.frac (1000100380252111146369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082F01AtanDown ^ 2) = (q11EdgeS003G036082F01AtanDown * q11EdgeS003G036082F01AtanDown) := pow_two q11EdgeS003G036082F01AtanDown
  have hBridge8 : (q11EdgeS003G036082F01AtanDown ^ 2) = N3.frac (1000100380252111146369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082F01AtanDown ^ 2)) = N3.frac (-1000100380252111146369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1000100380252111146369) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G036082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G036082F01AtanH5_exact : hsum (-q11EdgeS003G036082F01AtanDown ^ 2) 5 1 = q11EdgeS003G036082F01AtanH5 := by
  have hBridge1 : q11EdgeS003G036082F01AtanDown = N3.frac (-31624363713) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31624363713 : Int) * (-31624363713 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1000100380252111146369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G036082F01AtanDown * q11EdgeS003G036082F01AtanDown) = N3.frac (1000100380252111146369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082F01AtanDown ^ 2) = (q11EdgeS003G036082F01AtanDown * q11EdgeS003G036082F01AtanDown) := pow_two q11EdgeS003G036082F01AtanDown
  have hBridge8 : (q11EdgeS003G036082F01AtanDown ^ 2) = N3.frac (1000100380252111146369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082F01AtanDown ^ 2)) = N3.frac (-1000100380252111146369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1000100380252111146369) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1000100380252111146369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G036082F01AtanDown ^ 2)) * q11EdgeS003G036082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G036082F01AtanDown ^ 2)) * q11EdgeS003G036082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G036082F01AtanDown ^ 2)) * q11EdgeS003G036082F01AtanH6)) = q11EdgeS003G036082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082F01AtanDown ^ 2) 5 0 q11EdgeS003G036082F01AtanH6 q11EdgeS003G036082F01AtanH5 q11EdgeS003G036082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6712eeb8d4fbd6c6 : q11EdgeS003G036082F01AtanH4 = N3.frac (822135597562788557293175) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G036082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082F01AtanH4_exact : hsum (-q11EdgeS003G036082F01AtanDown ^ 2) 4 2 = q11EdgeS003G036082F01AtanH4 := by
  have hBridge1 : q11EdgeS003G036082F01AtanDown = N3.frac (-31624363713) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31624363713 : Int) * (-31624363713 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1000100380252111146369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G036082F01AtanDown * q11EdgeS003G036082F01AtanDown) = N3.frac (1000100380252111146369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082F01AtanDown ^ 2) = (q11EdgeS003G036082F01AtanDown * q11EdgeS003G036082F01AtanDown) := pow_two q11EdgeS003G036082F01AtanDown
  have hBridge8 : (q11EdgeS003G036082F01AtanDown ^ 2) = N3.frac (1000100380252111146369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082F01AtanDown ^ 2)) = N3.frac (-1000100380252111146369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1000100380252111146369) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082F01AtanH4 = N3.frac (822135597562788557293175) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_6712eeb8d4fbd6c6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1000100380252111146369 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-1000100380252111146369 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G036082F01AtanDown ^ 2)) * q11EdgeS003G036082F01AtanH5) = N3.frac (-1000100380252111146369) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-1000100380252111146369 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (822135597562788557293175 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G036082F01AtanDown ^ 2)) * q11EdgeS003G036082F01AtanH5)) = N3.frac (822135597562788557293175) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (822135597562788557293175 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (822135597562788557293175 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G036082F01AtanDown ^ 2)) * q11EdgeS003G036082F01AtanH5)) = q11EdgeS003G036082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082F01AtanDown ^ 2) 4 1 q11EdgeS003G036082F01AtanH5 q11EdgeS003G036082F01AtanH4 q11EdgeS003G036082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e6843374bf7fdd58 : q11EdgeS003G036082F01AtanH3 = N3.frac (62159395493930080299246125446689534234831060231) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G036082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082F01AtanH3_exact : hsum (-q11EdgeS003G036082F01AtanDown ^ 2) 3 3 = q11EdgeS003G036082F01AtanH3 := by
  have hBridge1 : q11EdgeS003G036082F01AtanDown = N3.frac (-31624363713) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31624363713 : Int) * (-31624363713 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1000100380252111146369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G036082F01AtanDown * q11EdgeS003G036082F01AtanDown) = N3.frac (1000100380252111146369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082F01AtanDown ^ 2) = (q11EdgeS003G036082F01AtanDown * q11EdgeS003G036082F01AtanDown) := pow_two q11EdgeS003G036082F01AtanDown
  have hBridge8 : (q11EdgeS003G036082F01AtanDown ^ 2) = N3.frac (1000100380252111146369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082F01AtanDown ^ 2)) = N3.frac (-1000100380252111146369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1000100380252111146369) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082F01AtanH3 = N3.frac (62159395493930080299246125446689534234831060231) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e6843374bf7fdd58
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082F01AtanH4 = N3.frac (822135597562788557293175) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_6712eeb8d4fbd6c6
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1000100380252111146369 : Int) * (822135597562788557293175 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-91357569304593495331208172726893109429970175 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G036082F01AtanDown ^ 2)) * q11EdgeS003G036082F01AtanH4) = N3.frac (-91357569304593495331208172726893109429970175) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-91357569304593495331208172726893109429970175 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62159395493930080299246125446689534234831060231 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G036082F01AtanDown ^ 2)) * q11EdgeS003G036082F01AtanH4)) = N3.frac (62159395493930080299246125446689534234831060231) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62159395493930080299246125446689534234831060231 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62159395493930080299246125446689534234831060231 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G036082F01AtanDown ^ 2)) * q11EdgeS003G036082F01AtanH4)) = q11EdgeS003G036082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082F01AtanDown ^ 2) 3 2 q11EdgeS003G036082F01AtanH4 q11EdgeS003G036082F01AtanH3 q11EdgeS003G036082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_16c39337cafade1d : q11EdgeS003G036082F01AtanH2 = N3.frac (32903826118580984039748335940717499809005341762345965708600222347277917) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G036082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082F01AtanH2_exact : hsum (-q11EdgeS003G036082F01AtanDown ^ 2) 2 4 = q11EdgeS003G036082F01AtanH2 := by
  have hBridge1 : q11EdgeS003G036082F01AtanDown = N3.frac (-31624363713) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31624363713 : Int) * (-31624363713 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1000100380252111146369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G036082F01AtanDown * q11EdgeS003G036082F01AtanDown) = N3.frac (1000100380252111146369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082F01AtanDown ^ 2) = (q11EdgeS003G036082F01AtanDown * q11EdgeS003G036082F01AtanDown) := pow_two q11EdgeS003G036082F01AtanDown
  have hBridge8 : (q11EdgeS003G036082F01AtanDown ^ 2) = N3.frac (1000100380252111146369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082F01AtanDown ^ 2)) = N3.frac (-1000100380252111146369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1000100380252111146369) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082F01AtanH2 = N3.frac (32903826118580984039748335940717499809005341762345965708600222347277917) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_16c39337cafade1d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082F01AtanH3 = N3.frac (62159395493930080299246125446689534234831060231) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e6843374bf7fdd58
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1000100380252111146369 : Int) * (62159395493930080299246125446689534234831060231 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-62165635069720837456285329298137036183124033244803917623885095951239 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G036082F01AtanDown ^ 2)) * q11EdgeS003G036082F01AtanH3) = N3.frac (-62165635069720837456285329298137036183124033244803917623885095951239) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-62165635069720837456285329298137036183124033244803917623885095951239 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (32903826118580984039748335940717499809005341762345965708600222347277917 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G036082F01AtanDown ^ 2)) * q11EdgeS003G036082F01AtanH3)) = N3.frac (32903826118580984039748335940717499809005341762345965708600222347277917) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (32903826118580984039748335940717499809005341762345965708600222347277917 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (32903826118580984039748335940717499809005341762345965708600222347277917 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G036082F01AtanDown ^ 2)) * q11EdgeS003G036082F01AtanH3)) = q11EdgeS003G036082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082F01AtanDown ^ 2) 2 3 q11EdgeS003G036082F01AtanH3 q11EdgeS003G036082F01AtanH2 q11EdgeS003G036082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ec19ee0bc03b1070 : q11EdgeS003G036082F01AtanH1 = N3.frac (12449420227181607725848801616112256648073313557122827468144661996589464699895327147045202536041) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G036082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082F01AtanH1_exact : hsum (-q11EdgeS003G036082F01AtanDown ^ 2) 1 5 = q11EdgeS003G036082F01AtanH1 := by
  have hBridge1 : q11EdgeS003G036082F01AtanDown = N3.frac (-31624363713) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31624363713 : Int) * (-31624363713 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1000100380252111146369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G036082F01AtanDown * q11EdgeS003G036082F01AtanDown) = N3.frac (1000100380252111146369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082F01AtanDown ^ 2) = (q11EdgeS003G036082F01AtanDown * q11EdgeS003G036082F01AtanDown) := pow_two q11EdgeS003G036082F01AtanDown
  have hBridge8 : (q11EdgeS003G036082F01AtanDown ^ 2) = N3.frac (1000100380252111146369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082F01AtanDown ^ 2)) = N3.frac (-1000100380252111146369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1000100380252111146369) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082F01AtanH1 = N3.frac (12449420227181607725848801616112256648073313557122827468144661996589464699895327147045202536041) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ec19ee0bc03b1070
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082F01AtanH2 = N3.frac (32903826118580984039748335940717499809005341762345965708600222347277917) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_16c39337cafade1d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1000100380252111146369 : Int) * (32903826118580984039748335940717499809005341762345965708600222347277917 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-32907129012942188521607941496504274667910582619779945257987723811174702215608987681508433373 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G036082F01AtanDown ^ 2)) * q11EdgeS003G036082F01AtanH2) = N3.frac (-32907129012942188521607941496504274667910582619779945257987723811174702215608987681508433373) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-32907129012942188521607941496504274667910582619779945257987723811174702215608987681508433373 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12449420227181607725848801616112256648073313557122827468144661996589464699895327147045202536041 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G036082F01AtanDown ^ 2)) * q11EdgeS003G036082F01AtanH2)) = N3.frac (12449420227181607725848801616112256648073313557122827468144661996589464699895327147045202536041) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12449420227181607725848801616112256648073313557122827468144661996589464699895327147045202536041 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12449420227181607725848801616112256648073313557122827468144661996589464699895327147045202536041 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G036082F01AtanDown ^ 2)) * q11EdgeS003G036082F01AtanH2)) = q11EdgeS003G036082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082F01AtanDown ^ 2) 1 4 q11EdgeS003G036082F01AtanH2 q11EdgeS003G036082F01AtanH1 q11EdgeS003G036082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_532d31d42c249692 : q11EdgeS003G036082F01AtanH0 = N3.frac (943960550799701272771885571124194143702931703515283145136302963520964935154701596685908150953228475927575125167162717) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G036082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082F01AtanH0_exact : hsum (-q11EdgeS003G036082F01AtanDown ^ 2) 0 6 = q11EdgeS003G036082F01AtanH0 := by
  have hBridge1 : q11EdgeS003G036082F01AtanDown = N3.frac (-31624363713) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31624363713 : Int) * (-31624363713 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1000100380252111146369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G036082F01AtanDown * q11EdgeS003G036082F01AtanDown) = N3.frac (1000100380252111146369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082F01AtanDown ^ 2) = (q11EdgeS003G036082F01AtanDown * q11EdgeS003G036082F01AtanDown) := pow_two q11EdgeS003G036082F01AtanDown
  have hBridge8 : (q11EdgeS003G036082F01AtanDown ^ 2) = N3.frac (1000100380252111146369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082F01AtanDown ^ 2)) = N3.frac (-1000100380252111146369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1000100380252111146369) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082F01AtanH0 = N3.frac (943960550799701272771885571124194143702931703515283145136302963520964935154701596685908150953228475927575125167162717) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_532d31d42c249692
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082F01AtanH1 = N3.frac (12449420227181607725848801616112256648073313557122827468144661996589464699895327147045202536041) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ec19ee0bc03b1070
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1000100380252111146369 : Int) * (12449420227181607725848801616112256648073313557122827468144661996589464699895327147045202536041 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-4150223301040883273578831285511563481799522680291665311202846518697744971950033651247630804939806679334360849595043 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G036082F01AtanDown ^ 2)) * q11EdgeS003G036082F01AtanH1) = N3.frac (-4150223301040883273578831285511563481799522680291665311202846518697744971950033651247630804939806679334360849595043) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-4150223301040883273578831285511563481799522680291665311202846518697744971950033651247630804939806679334360849595043 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (943960550799701272771885571124194143702931703515283145136302963520964935154701596685908150953228475927575125167162717 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G036082F01AtanDown ^ 2)) * q11EdgeS003G036082F01AtanH1)) = N3.frac (943960550799701272771885571124194143702931703515283145136302963520964935154701596685908150953228475927575125167162717) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (943960550799701272771885571124194143702931703515283145136302963520964935154701596685908150953228475927575125167162717 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (943960550799701272771885571124194143702931703515283145136302963520964935154701596685908150953228475927575125167162717 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G036082F01AtanDown ^ 2)) * q11EdgeS003G036082F01AtanH1)) = q11EdgeS003G036082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082F01AtanDown ^ 2) 0 5 q11EdgeS003G036082F01AtanH1 q11EdgeS003G036082F01AtanH0 q11EdgeS003G036082F01AtanH1_exact hBridge33
theorem q11EdgeS003G036082F01AtanP0_exact : (q11EdgeS003G036082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G036082F01AtanP0 := by
  have hBridge1 : q11EdgeS003G036082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G036082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_bc2ce69ec817382e : q11EdgeS003G036082F01AtanP1 = N3.frac (1000100380252111146369) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G036082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082F01AtanP1_exact : (q11EdgeS003G036082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G036082F01AtanP1 := by
  have hBridge1 : q11EdgeS003G036082F01AtanP1 = N3.frac (1000100380252111146369) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_bc2ce69ec817382e
  have hBridge2 : q11EdgeS003G036082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G036082F01AtanDown = N3.frac (-31624363713) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31624363713 : Int) * (-31624363713 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1000100380252111146369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G036082F01AtanDown * q11EdgeS003G036082F01AtanDown) = N3.frac (1000100380252111146369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082F01AtanDown ^ 2) = (q11EdgeS003G036082F01AtanDown * q11EdgeS003G036082F01AtanDown) := pow_two q11EdgeS003G036082F01AtanDown
  have hBridge10 : (q11EdgeS003G036082F01AtanDown ^ 2) = N3.frac (1000100380252111146369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1000100380252111146369 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1000100380252111146369 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082F01AtanP0 * (q11EdgeS003G036082F01AtanDown ^ 2)) = N3.frac (1000100380252111146369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1000100380252111146369 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (1000100380252111146369 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082F01AtanP0 * (q11EdgeS003G036082F01AtanDown ^ 2)) = q11EdgeS003G036082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082F01AtanDown ^ 2) 0 q11EdgeS003G036082F01AtanP0 q11EdgeS003G036082F01AtanP1 q11EdgeS003G036082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_083965ceadce4b94 : q11EdgeS003G036082F01AtanP2 = N3.frac (1000200770580417306635305070563491341884161) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G036082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082F01AtanP2_exact : (q11EdgeS003G036082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G036082F01AtanP2 := by
  have hBridge1 : q11EdgeS003G036082F01AtanP2 = N3.frac (1000200770580417306635305070563491341884161) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_083965ceadce4b94
  have hBridge2 : q11EdgeS003G036082F01AtanP1 = N3.frac (1000100380252111146369) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_bc2ce69ec817382e
  have hBridge3 : q11EdgeS003G036082F01AtanDown = N3.frac (-31624363713) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31624363713 : Int) * (-31624363713 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1000100380252111146369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G036082F01AtanDown * q11EdgeS003G036082F01AtanDown) = N3.frac (1000100380252111146369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082F01AtanDown ^ 2) = (q11EdgeS003G036082F01AtanDown * q11EdgeS003G036082F01AtanDown) := pow_two q11EdgeS003G036082F01AtanDown
  have hBridge10 : (q11EdgeS003G036082F01AtanDown ^ 2) = N3.frac (1000100380252111146369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1000100380252111146369 : Int) * (1000100380252111146369 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (1000200770580417306635305070563491341884161 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082F01AtanP1 * (q11EdgeS003G036082F01AtanDown ^ 2)) = N3.frac (1000200770580417306635305070563491341884161) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1000200770580417306635305070563491341884161 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (1000200770580417306635305070563491341884161 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082F01AtanP1 * (q11EdgeS003G036082F01AtanDown ^ 2)) = q11EdgeS003G036082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082F01AtanDown ^ 2) 1 q11EdgeS003G036082F01AtanP1 q11EdgeS003G036082F01AtanP2 q11EdgeS003G036082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e4310d09b6d0f5b2 : q11EdgeS003G036082F01AtanP3 = N3.frac (1000301170985929931794731299164708656692859571082601934113761409) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G036082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082F01AtanP3_exact : (q11EdgeS003G036082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G036082F01AtanP3 := by
  have hBridge1 : q11EdgeS003G036082F01AtanP3 = N3.frac (1000301170985929931794731299164708656692859571082601934113761409) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e4310d09b6d0f5b2
  have hBridge2 : q11EdgeS003G036082F01AtanP2 = N3.frac (1000200770580417306635305070563491341884161) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_083965ceadce4b94
  have hBridge3 : q11EdgeS003G036082F01AtanDown = N3.frac (-31624363713) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31624363713 : Int) * (-31624363713 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1000100380252111146369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G036082F01AtanDown * q11EdgeS003G036082F01AtanDown) = N3.frac (1000100380252111146369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082F01AtanDown ^ 2) = (q11EdgeS003G036082F01AtanDown * q11EdgeS003G036082F01AtanDown) := pow_two q11EdgeS003G036082F01AtanDown
  have hBridge10 : (q11EdgeS003G036082F01AtanDown ^ 2) = N3.frac (1000100380252111146369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1000200770580417306635305070563491341884161 : Int) * (1000100380252111146369 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (1000301170985929931794731299164708656692859571082601934113761409 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082F01AtanP2 * (q11EdgeS003G036082F01AtanDown ^ 2)) = N3.frac (1000301170985929931794731299164708656692859571082601934113761409) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1000301170985929931794731299164708656692859571082601934113761409 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (1000301170985929931794731299164708656692859571082601934113761409 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082F01AtanP2 * (q11EdgeS003G036082F01AtanDown ^ 2)) = q11EdgeS003G036082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082F01AtanDown ^ 2) 2 q11EdgeS003G036082F01AtanP2 q11EdgeS003G036082F01AtanP3 q11EdgeS003G036082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9324aae5f162ee41 : q11EdgeS003G036082F01AtanP4 = N3.frac (1000401581469660574372800731366798499574557791913082096498276164370952416881542673921) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G036082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082F01AtanP4_exact : (q11EdgeS003G036082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G036082F01AtanP4 := by
  have hBridge1 : q11EdgeS003G036082F01AtanP4 = N3.frac (1000401581469660574372800731366798499574557791913082096498276164370952416881542673921) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9324aae5f162ee41
  have hBridge2 : q11EdgeS003G036082F01AtanP3 = N3.frac (1000301170985929931794731299164708656692859571082601934113761409) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e4310d09b6d0f5b2
  have hBridge3 : q11EdgeS003G036082F01AtanDown = N3.frac (-31624363713) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31624363713 : Int) * (-31624363713 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1000100380252111146369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G036082F01AtanDown * q11EdgeS003G036082F01AtanDown) = N3.frac (1000100380252111146369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082F01AtanDown ^ 2) = (q11EdgeS003G036082F01AtanDown * q11EdgeS003G036082F01AtanDown) := pow_two q11EdgeS003G036082F01AtanDown
  have hBridge10 : (q11EdgeS003G036082F01AtanDown ^ 2) = N3.frac (1000100380252111146369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1000301170985929931794731299164708656692859571082601934113761409 : Int) * (1000100380252111146369 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (1000401581469660574372800731366798499574557791913082096498276164370952416881542673921 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082F01AtanP3 * (q11EdgeS003G036082F01AtanDown ^ 2)) = N3.frac (1000401581469660574372800731366798499574557791913082096498276164370952416881542673921) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1000401581469660574372800731366798499574557791913082096498276164370952416881542673921 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (1000401581469660574372800731366798499574557791913082096498276164370952416881542673921 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082F01AtanP3 * (q11EdgeS003G036082F01AtanDown ^ 2)) = q11EdgeS003G036082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082F01AtanDown ^ 2) 3 q11EdgeS003G036082F01AtanP3 q11EdgeS003G036082F01AtanP4 q11EdgeS003G036082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_eba9d0078c1dd761 : q11EdgeS003G036082F01AtanP5 = N3.frac (1000502002032620888434932948302662874366030271977405255384571146288522257517058330758965101579416870142849) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G036082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082F01AtanP5_exact : (q11EdgeS003G036082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G036082F01AtanP5 := by
  have hBridge1 : q11EdgeS003G036082F01AtanP5 = N3.frac (1000502002032620888434932948302662874366030271977405255384571146288522257517058330758965101579416870142849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_eba9d0078c1dd761
  have hBridge2 : q11EdgeS003G036082F01AtanP4 = N3.frac (1000401581469660574372800731366798499574557791913082096498276164370952416881542673921) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9324aae5f162ee41
  have hBridge3 : q11EdgeS003G036082F01AtanDown = N3.frac (-31624363713) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31624363713 : Int) * (-31624363713 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1000100380252111146369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G036082F01AtanDown * q11EdgeS003G036082F01AtanDown) = N3.frac (1000100380252111146369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082F01AtanDown ^ 2) = (q11EdgeS003G036082F01AtanDown * q11EdgeS003G036082F01AtanDown) := pow_two q11EdgeS003G036082F01AtanDown
  have hBridge10 : (q11EdgeS003G036082F01AtanDown ^ 2) = N3.frac (1000100380252111146369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1000401581469660574372800731366798499574557791913082096498276164370952416881542673921 : Int) * (1000100380252111146369 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (1000502002032620888434932948302662874366030271977405255384571146288522257517058330758965101579416870142849 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082F01AtanP4 * (q11EdgeS003G036082F01AtanDown ^ 2)) = N3.frac (1000502002032620888434932948302662874366030271977405255384571146288522257517058330758965101579416870142849) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1000502002032620888434932948302662874366030271977405255384571146288522257517058330758965101579416870142849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (1000502002032620888434932948302662874366030271977405255384571146288522257517058330758965101579416870142849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082F01AtanP4 * (q11EdgeS003G036082F01AtanDown ^ 2)) = q11EdgeS003G036082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082F01AtanDown ^ 2) 4 q11EdgeS003G036082F01AtanP4 q11EdgeS003G036082F01AtanP5 q11EdgeS003G036082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_675a1889ca1ab2df : q11EdgeS003G036082F01AtanP6 = N3.frac (1000602432675822629596637667188919695527592484127862863304087144941276141027507639043804089836597677591525258808871670177665281) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G036082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082F01AtanP6_exact : (q11EdgeS003G036082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G036082F01AtanP6 := by
  have hBridge1 : q11EdgeS003G036082F01AtanP6 = N3.frac (1000602432675822629596637667188919695527592484127862863304087144941276141027507639043804089836597677591525258808871670177665281) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_675a1889ca1ab2df
  have hBridge2 : q11EdgeS003G036082F01AtanP5 = N3.frac (1000502002032620888434932948302662874366030271977405255384571146288522257517058330758965101579416870142849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_eba9d0078c1dd761
  have hBridge3 : q11EdgeS003G036082F01AtanDown = N3.frac (-31624363713) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31624363713 : Int) * (-31624363713 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1000100380252111146369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G036082F01AtanDown * q11EdgeS003G036082F01AtanDown) = N3.frac (1000100380252111146369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082F01AtanDown ^ 2) = (q11EdgeS003G036082F01AtanDown * q11EdgeS003G036082F01AtanDown) := pow_two q11EdgeS003G036082F01AtanDown
  have hBridge10 : (q11EdgeS003G036082F01AtanDown ^ 2) = N3.frac (1000100380252111146369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1000502002032620888434932948302662874366030271977405255384571146288522257517058330758965101579416870142849 : Int) * (1000100380252111146369 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (1000602432675822629596637667188919695527592484127862863304087144941276141027507639043804089836597677591525258808871670177665281 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082F01AtanP5 * (q11EdgeS003G036082F01AtanDown ^ 2)) = N3.frac (1000602432675822629596637667188919695527592484127862863304087144941276141027507639043804089836597677591525258808871670177665281) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1000602432675822629596637667188919695527592484127862863304087144941276141027507639043804089836597677591525258808871670177665281 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (1000602432675822629596637667188919695527592484127862863304087144941276141027507639043804089836597677591525258808871670177665281 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082F01AtanP5 * (q11EdgeS003G036082F01AtanDown ^ 2)) = q11EdgeS003G036082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082F01AtanDown ^ 2) 5 q11EdgeS003G036082F01AtanP5 q11EdgeS003G036082F01AtanP6 q11EdgeS003G036082F01AtanP5_exact hBridge19
def q11EdgeS003G036082F01AtanSeries : QI := ⟨((-29322342618603387636808111064476104209788636053149503435663177821582873454140350223394471199611209174569649913782785810888931363534056896815789870477633 : Rat) / (5005 * 2 ^ 494)), ((-29322342618346201226889191601087267893632775593799461405815931470127890692889683434799115879812808128546412859857516121402143555984780091346964435635903 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS003G036082F01AtanShifted : QI := ⟨((3184279653067298808524307529459146168527544859001562175687199355348676128333301042837398759151829920112834018438631986249350850619044324286884030209002609996337478799 : Rat) / (477313995361328125 * 2 ^ 494)), ((3184279653091826015939973939252531889306259125813837462337726405507072454730318314750606885829564264177827735327357089300171075189185448804812232015391454224819454833 : Rat) / (477313995361328125 * 2 ^ 494))⟩
def q11EdgeS003G036082F01AtanPositive : QI := ⟨((35163648371671203350746914311564327344287404801655029571196493002979573883217099402442304467049720474466594732881004070147375088111044152603404078821173616694848093327 : Rat) / (477313995361328125 * 2 ^ 494)), ((35163648371695730558284645967407178230051001053897889212224142972700768495630132928909614043358649560162073856377797745976749482917612153274392570614084631766751806321 : Rat) / (477313995361328125 * 2 ^ 494))⟩
def q11EdgeS003G036082F01AtanValue : QI := ⟨((1583695667315 : Rat) / 1099511627776), ((791847833659 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_0fcbcfbd2a4ba2ad : q11EdgeS003G036082F01AtanSeries.lo = N3.frac (-29322342618603387636808111064476104209788636053149503435663177821582873454140350223394471199611209174569649913782785810888931363534056896815789870477633) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G036082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6e10724926e6274d : q11EdgeS003G036082F01AtanSeries.hi = N3.frac (-29322342618346201226889191601087267893632775593799461405815931470127890692889683434799115879812808128546412859857516121402143555984780091346964435635903) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G036082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082F01AtanSeries_exact : atser q11EdgeS003G036082F01AtanRatio = q11EdgeS003G036082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G036082F01AtanRatio q11EdgeS003G036082F01AtanDown q11EdgeS003G036082F01AtanUp q11EdgeS003G036082F01AtanH0 q11EdgeS003G036082F01AtanP6 q11EdgeS003G036082F01AtanSeries
    q11EdgeS003G036082F01AtanDown_exact q11EdgeS003G036082F01AtanUp_exact q11EdgeS003G036082F01AtanH0_exact q11EdgeS003G036082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082F01AtanDown = N3.frac (-31624363713) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G036082F01AtanUp = N3.frac (-126497454851) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G036082F01AtanH0 = N3.frac (943960550799701272771885571124194143702931703515283145136302963520964935154701596685908150953228475927575125167162717) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_532d31d42c249692
  have hBridge7 : q11EdgeS003G036082F01AtanP6 = N3.frac (1000602432675822629596637667188919695527592484127862863304087144941276141027507639043804089836597677591525258808871670177665281) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_675a1889ca1ab2df
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-31624363713 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31624363712 rfl
  have hBridge11 : q11EdgeS003G036082F01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-31624363713 : Int) * (943960550799701272771885571124194143702931703515283145136302963520964935154701596685908150953228475927575125167162717 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (-29852151789213566061887132982048245894486100816365994835969011878546766210051743215576994787456204974322300804417853686661288221 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G036082F01AtanDown * q11EdgeS003G036082F01AtanH0) = N3.frac (-29852151789213566061887132982048245894486100816365994835969011878546766210051743215576994787456204974322300804417853686661288221) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G036082F01AtanDown) = N3.frac (31624363713) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-31624363713) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (31624363713 : Int) * (1000602432675822629596637667188919695527592484127862863304087144941276141027507639043804089836597677591525258808871670177665281 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (31643415263052810659840148069058242734913804145304714786514052791070664710222983115007180076109491694605504630998214848840262175516348353 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G036082F01AtanDown) * q11EdgeS003G036082F01AtanP6) = N3.frac (31643415263052810659840148069058242734913804145304714786514052791070664710222983115007180076109491694605504630998214848840262175516348353) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (31643415263052810659840148069058242734913804145304714786514052791070664710222983115007180076109491694605504630998214848840262175516348353 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (31643415263052810659840148069058242734913804145304714786514052791070664710222983115007180076109491694605504630998214848840262175516348353 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G036082F01AtanDown) * q11EdgeS003G036082F01AtanP6) / (13 : Rat)) = N3.frac (31643415263052810659840148069058242734913804145304714786514052791070664710222983115007180076109491694605504630998214848840262175516348353) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-29852151789213566061887132982048245894486100816365994835969011878546766210051743215576994787456204974322300804417853686661288221 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (31643415263052810659840148069058242734913804145304714786514052791070664710222983115007180076109491694605504630998214848840262175516348353 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-29322342618603387636808111064476104209788636053149503435663177821582873454140350223394471199611209174569649913782785810888931363534056896815789870477633 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G036082F01AtanDown * q11EdgeS003G036082F01AtanH0) - (((-q11EdgeS003G036082F01AtanDown) * q11EdgeS003G036082F01AtanP6) / (13 : Rat))) = N3.frac (-29322342618603387636808111064476104209788636053149503435663177821582873454140350223394471199611209174569649913782785810888931363534056896815789870477633) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-29852151789213566061887132982048245894486100816365994835969011878546766210051743215576994787456204974322300804417853686661288221 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (31643415263052810659840148069058242734913804145304714786514052791070664710222983115007180076109491694605504630998214848840262175516348353 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-29322342618579022207055560400268027295775461206243619806471293191197257633491225811567599502612653645911045605177939572323062738100449894940642282245823 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G036082F01AtanDown * q11EdgeS003G036082F01AtanH0) + (((-q11EdgeS003G036082F01AtanDown) * q11EdgeS003G036082F01AtanP6) / (13 : Rat))) = N3.frac (-29322342618579022207055560400268027295775461206243619806471293191197257633491225811567599502612653645911045605177939572323062738100449894940642282245823) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-126497454851 : Int) * 274877906944 - (-31624363713 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS003G036082F01AtanUp - q11EdgeS003G036082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-29322342618579022207055560400268027295775461206243619806471293191197257633491225811567599502612653645911045605177939572323062738100449894940642282245823 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-29322342618346201226889191601087267893632775593799461405815931470127890692889683434799115879812808128546412859857516121402143555984780091346964435635903 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G036082F01AtanDown * q11EdgeS003G036082F01AtanH0) + (((-q11EdgeS003G036082F01AtanDown) * q11EdgeS003G036082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G036082F01AtanUp - q11EdgeS003G036082F01AtanDown)) = N3.frac (-29322342618346201226889191601087267893632775593799461405815931470127890692889683434799115879812808128546412859857516121402143555984780091346964435635903) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G036082F01AtanSeries.lo = N3.frac (-29322342618603387636808111064476104209788636053149503435663177821582873454140350223394471199611209174569649913782785810888931363534056896815789870477633) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0fcbcfbd2a4ba2ad
  have hBridge53 : q11EdgeS003G036082F01AtanSeries.hi = N3.frac (-29322342618346201226889191601087267893632775593799461405815931470127890692889683434799115879812808128546412859857516121402143555984780091346964435635903) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6e10724926e6274d
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-29322342618603387636808111064476104209788636053149503435663177821582873454140350223394471199611209174569649913782785810888931363534056896815789870477633 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (-29322342618603387636808111064476104209788636053149503435663177821582873454140350223394471199611209174569649913782785810888931363534056896815789870477633 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G036082F01AtanDown * q11EdgeS003G036082F01AtanH0) - (((-q11EdgeS003G036082F01AtanDown) * q11EdgeS003G036082F01AtanP6) / (13 : Rat))) = q11EdgeS003G036082F01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-29322342618346201226889191601087267893632775593799461405815931470127890692889683434799115879812808128546412859857516121402143555984780091346964435635903 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (-29322342618346201226889191601087267893632775593799461405815931470127890692889683434799115879812808128546412859857516121402143555984780091346964435635903 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G036082F01AtanDown * q11EdgeS003G036082F01AtanH0) + (((-q11EdgeS003G036082F01AtanDown) * q11EdgeS003G036082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G036082F01AtanUp - q11EdgeS003G036082F01AtanDown)) = q11EdgeS003G036082F01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_af862ce92ee00719 : q11EdgeS003G036082F01AtanShifted.lo = N3.frac (3184279653067298808524307529459146168527544859001562175687199355348676128333301042837398759151829920112834018438631986249350850619044324286884030209002609996337478799) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G036082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3cf4439a0f0fba42 : q11EdgeS003G036082F01AtanShifted.hi = N3.frac (3184279653091826015939973939252531889306259125813837462337726405507072454730318314750606885829564264177827735327357089300171075189185448804812232015391454224819454833) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G036082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082F01AtanShifted_exact : atanS q11EdgeS003G036082F01AtanReduced = q11EdgeS003G036082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G036082F01AtanReduced q11EdgeS003G036082F01AtanRatio q11EdgeS003G036082F01AtanIndex q11EdgeS003G036082F01AtanSeries q11EdgeS003G036082F01AtanShifted
    q11EdgeS003G036082F01AtanIndex_exact q11EdgeS003G036082F01AtanRatio_exact q11EdgeS003G036082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G036082F01AtanSeries.lo = N3.frac (-29322342618603387636808111064476104209788636053149503435663177821582873454140350223394471199611209174569649913782785810888931363534056896815789870477633) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0fcbcfbd2a4ba2ad
  have hBridge9 : q11EdgeS003G036082F01AtanSeries.hi = N3.frac (-29322342618346201226889191601087267893632775593799461405815931470127890692889683434799115879812808128546412859857516121402143555984780091346964435635903) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6e10724926e6274d
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (-29322342618603387636808111064476104209788636053149503435663177821582873454140350223394471199611209174569649913782785810888931363534056896815789870477633 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (3184279653067298808524307529459146168527544859001562175687199355348676128333301042837398759151829920112834018438631986249350850619044324286884030209002609996337478799 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G036082F01AtanSeries.lo) = N3.frac (3184279653067298808524307529459146168527544859001562175687199355348676128333301042837398759151829920112834018438631986249350850619044324286884030209002609996337478799) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (-29322342618346201226889191601087267893632775593799461405815931470127890692889683434799115879812808128546412859857516121402143555984780091346964435635903 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (3184279653091826015939973939252531889306259125813837462337726405507072454730318314750606885829564264177827735327357089300171075189185448804812232015391454224819454833 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G036082F01AtanSeries.hi) = N3.frac (3184279653091826015939973939252531889306259125813837462337726405507072454730318314750606885829564264177827735327357089300171075189185448804812232015391454224819454833) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G036082F01AtanShifted.lo = N3.frac (3184279653067298808524307529459146168527544859001562175687199355348676128333301042837398759151829920112834018438631986249350850619044324286884030209002609996337478799) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_af862ce92ee00719
  have hBridge21 : q11EdgeS003G036082F01AtanShifted.hi = N3.frac (3184279653091826015939973939252531889306259125813837462337726405507072454730318314750606885829564264177827735327357089300171075189185448804812232015391454224819454833) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3cf4439a0f0fba42
  have hInt22 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (3184279653067298808524307529459146168527544859001562175687199355348676128333301042837398759151829920112834018438631986249350850619044324286884030209002609996337478799 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (3184279653067298808524307529459146168527544859001562175687199355348676128333301042837398759151829920112834018438631986249350850619044324286884030209002609996337478799 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G036082F01AtanSeries.lo) = q11EdgeS003G036082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (3184279653091826015939973939252531889306259125813837462337726405507072454730318314750606885829564264177827735327357089300171075189185448804812232015391454224819454833 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (3184279653091826015939973939252531889306259125813837462337726405507072454730318314750606885829564264177827735327357089300171075189185448804812232015391454224819454833 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G036082F01AtanSeries.hi) = q11EdgeS003G036082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G036082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_367c53e123a5c175 : q11EdgeS003G036082F01AtanPositive.lo = N3.frac (35163648371671203350746914311564327344287404801655029571196493002979573883217099402442304467049720474466594732881004070147375088111044152603404078821173616694848093327) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G036082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bdb44bebe8d39614 : q11EdgeS003G036082F01AtanPositive.hi = N3.frac (35163648371695730558284645967407178230051001053897889212224142972700768495630132928909614043358649560162073856377797745976749482917612153274392570614084631766751806321) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G036082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082F01AtanPositive_exact : atanP q11EdgeS003G036082F01AtanMagnitude = q11EdgeS003G036082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G036082F01AtanMagnitude q11EdgeS003G036082F01AtanReduced q11EdgeS003G036082F01AtanShifted q11EdgeS003G036082F01AtanPositive
    q11EdgeS003G036082F01AtanReduced_exact q11EdgeS003G036082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082F01AtanMagnitude = N3.frac (310658916977906021149) (40751696431250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40751696431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40751696431249999999 rfl
  have hInt7 : (1 : Int) * 40751696431250000000 < (310658916977906021149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 269907220546656021148 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G036082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G036082F01AtanShifted.lo = N3.frac (3184279653067298808524307529459146168527544859001562175687199355348676128333301042837398759151829920112834018438631986249350850619044324286884030209002609996337478799) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_af862ce92ee00719
  have hBridge24 : q11EdgeS003G036082F01AtanShifted.hi = N3.frac (3184279653091826015939973939252531889306259125813837462337726405507072454730318314750606885829564264177827735327357089300171075189185448804812232015391454224819454833) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3cf4439a0f0fba42
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) - (3184279653091826015939973939252531889306259125813837462337726405507072454730318314750606885829564264177827735327357089300171075189185448804812232015391454224819454833 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (35163648371671203350746914311564327344287404801655029571196493002979573883217099402442304467049720474466594732881004070147375088111044152603404078821173616694848093327 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G036082F01AtanShifted.hi) = N3.frac (35163648371671203350746914311564327344287404801655029571196493002979573883217099402442304467049720474466594732881004070147375088111044152603404078821173616694848093327) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) - (3184279653067298808524307529459146168527544859001562175687199355348676128333301042837398759151829920112834018438631986249350850619044324286884030209002609996337478799 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (35163648371695730558284645967407178230051001053897889212224142972700768495630132928909614043358649560162073856377797745976749482917612153274392570614084631766751806321 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G036082F01AtanShifted.lo) = N3.frac (35163648371695730558284645967407178230051001053897889212224142972700768495630132928909614043358649560162073856377797745976749482917612153274392570614084631766751806321) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G036082F01AtanPositive.lo = N3.frac (35163648371671203350746914311564327344287404801655029571196493002979573883217099402442304467049720474466594732881004070147375088111044152603404078821173616694848093327) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_367c53e123a5c175
  have hBridge46 : q11EdgeS003G036082F01AtanPositive.hi = N3.frac (35163648371695730558284645967407178230051001053897889212224142972700768495630132928909614043358649560162073856377797745976749482917612153274392570614084631766751806321) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bdb44bebe8d39614
  have hInt47 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (35163648371671203350746914311564327344287404801655029571196493002979573883217099402442304467049720474466594732881004070147375088111044152603404078821173616694848093327 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (35163648371671203350746914311564327344287404801655029571196493002979573883217099402442304467049720474466594732881004070147375088111044152603404078821173616694848093327 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G036082F01AtanShifted.hi) = q11EdgeS003G036082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (35163648371695730558284645967407178230051001053897889212224142972700768495630132928909614043358649560162073856377797745976749482917612153274392570614084631766751806321 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (35163648371695730558284645967407178230051001053897889212224142972700768495630132928909614043358649560162073856377797745976749482917612153274392570614084631766751806321 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G036082F01AtanShifted.lo) = q11EdgeS003G036082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G036082F01AtanValue_exact : atanI q11EdgeS003G036082F01AtanArgument = q11EdgeS003G036082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G036082F01AtanArgument q11EdgeS003G036082F01AtanMagnitude q11EdgeS003G036082F01AtanPositive q11EdgeS003G036082F01AtanValue
    q11EdgeS003G036082F01AtanMagnitude_exact q11EdgeS003G036082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082F01AtanArgument = N3.frac (310658916977906021149) (40751696431250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40751696431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40751696431249999999 rfl
  have hInt7 : (0 : Int) * 40751696431250000000 ≤ (310658916977906021149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 310658916977906021149 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G036082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G036082F01AtanPositive.lo = N3.frac (35163648371671203350746914311564327344287404801655029571196493002979573883217099402442304467049720474466594732881004070147375088111044152603404078821173616694848093327) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_367c53e123a5c175
  have hBridge10 : q11EdgeS003G036082F01AtanPositive.hi = N3.frac (35163648371695730558284645967407178230051001053897889212224142972700768495630132928909614043358649560162073856377797745976749482917612153274392570614084631766751806321) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bdb44bebe8d39614
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1583695667315 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) ≤ (35163648371671203350746914311564327344287404801655029571196493002979573883217099402442304467049720474466594732881004070147375088111044152603404078821173616694848093327 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 23616249728595659515004636116726974884980058469052298859745089638126894134415661383580509244162549394866105192686465416077239288930548294626518026857516167019733450752 rfl
  have hInt13 : (35163648371671203350746914311564327344287404801655029571196493002979573883217099402442304467049720474466594732881004070147375088111044152603404078821173616694848093327 : Int) * 1099511627776 < ((1583695667315 : Int)+1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 796799481297373481971760969389895990444525443507358343458161272693395791823286942516572077451165160844728854598909814534818708373885874057829365142483832980266549247 rfl
  have hBridge14 : (rdn q11EdgeS003G036082F01AtanPositive.lo) = N3.frac (1583695667315) 1099511627776 := root129_rdn_cert (1583695667315 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1583695667318 : Int)-1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) < (35163648371695730558284645967407178230051001053897889212224142972700768495630132928909614043358649560162073856377797745976749482917612153274392570614084631766751806321 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1758101193420703375508640602868373161330585423339436085446388998022222206070895830129851457322768403629780726093622624357586368114096787444630122086837324190995972095 rfl
  have hInt17 : (35163648371695730558284645967407178230051001053897889212224142972700768495630132928909614043358649560162073856377797745976749482917612153274392570614084631766751806321 : Int) * 1099511627776 ≤ (1583695667318 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 22654948016472329621467756483248497714093998489220221117756861912798067720168052495967229864290946152081053321191752606254471629190337381239717269913162675809004027904 rfl
  have hBridge18 : (rup q11EdgeS003G036082F01AtanPositive.hi) = N3.frac (1583695667318) 1099511627776 := root129_rup_cert (1583695667318 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G036082F01AtanValue.lo = N3.frac (1583695667315) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G036082F01AtanValue.hi = N3.frac (791847833659) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1583695667315 : Int) * 1099511627776 = (1583695667315 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G036082F01AtanPositive.lo) = q11EdgeS003G036082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1583695667318 : Int) * 549755813888 = (791847833659 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G036082F01AtanPositive.hi) = q11EdgeS003G036082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G036082F01 : EV := ⟨⟨((2191614198335 : Rat) / 1099511627776), ((2191614198341 : Rat) / 1099511627776)⟩, ⟨((2943024347143 : Rat) / 2199023255552), ((2943024347145 : Rat) / 2199023255552)⟩, ⟨((1583695667315 : Rat) / 1099511627776), ((791847833659 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G036082F01AtU_exact : edge q11EdgeS003G036082F01U q11EdgeS003G036082Y = q11EdgeS003G036082F01 := by
  refine q11Edge082_exact q11EdgeS003G036082F01U q11EdgeS003G036082Y q11EdgeS003G036082F01LogArgument q11EdgeS003G036082F01AtanArgument q11EdgeS003G036082F01LogValue q11EdgeS003G036082F01AtanValue q11EdgeS003G036082F01
    q11EdgeS003G036082F01LogArgument_exact q11EdgeS003G036082F01AtanArgument_exact q11EdgeS003G036082F01LogValue_exact q11EdgeS003G036082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082F01U = N3.frac (310658916977906021149) (82178501983928005000) := rfl
  have hBridge5 : q11EdgeS003G036082Y = N3.frac (8150339286250000) (16435700396785601) := rfl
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
  have hInt17 : 0 < (82178501983928005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82178501983928004999 rfl
  have hInt18 : (0 : Int) * 82178501983928005000 ≤ (310658916977906021149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 310658916977906021149 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G036082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (16435700396785601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16435700396785600 rfl
  have hInt22 : (0 : Int) * 16435700396785601 ≤ (8150339286250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8150339286250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G036082F01LogValue.lo = N3.frac (2943024347143) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G036082F01LogValue.hi = N3.frac (2943024347145) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2943024347143 : Int) * (2199023255552 : Int) = (2943024347143 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082F01LogValue.lo) = N3.frac (2943024347143) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2943024347145 : Int) * (2199023255552 : Int) = (2943024347145 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082F01LogValue.hi) = N3.frac (2943024347145) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G036082F01AtanValue.lo = N3.frac (1583695667315) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G036082F01AtanValue.hi = N3.frac (791847833659) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2943024347143 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (744001091591 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082F01LogValue.lo) - (1 : Rat)) = N3.frac (744001091591) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (180712436969083852335884533760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (310658916977906021149 : Int) * (744001091591 : Int) * (180712436969083852335884533760000 : Int) = (231130573344039922564267532058059 : Int) * 82178501983928005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G036082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082F01LogValue.lo) - (1 : Rat))) = N3.frac (231130573344039922564267532058059) (180712436969083852335884533760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (16435700396785601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1129452731056774077099278336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (8150339286250000 : Int) * (1583695667315 : Int) * (1129452731056774077099278336 : Int) = (806728563423834659619921875 : Int) * 16435700396785601 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G036082Y * q11EdgeS003G036082F01AtanValue.lo) = N3.frac (806728563423834659619921875) (1129452731056774077099278336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (180712436969083852335884533760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1129452731056774077099278336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (180712436969083852335884533760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((231130573344039922564267532058059 : Int) * 1129452731056774077099278336 + (806728563423834659619921875 : Int) * 180712436969083852335884533760000) * (180712436969083852335884533760000 : Int) = (360207143491853468103455032058059 : Int) * 180712436969083852335884533760000 * 1129452731056774077099278336 := rfl
  have hBridge57 : ((q11EdgeS003G036082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082F01AtanValue.lo)) = N3.frac (360207143491853468103455032058059) (180712436969083852335884533760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2943024347145 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (744001091593 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082F01LogValue.hi) - (1 : Rat)) = N3.frac (744001091593) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (180712436969083852335884533760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (310658916977906021149 : Int) * (744001091593 : Int) * (180712436969083852335884533760000 : Int) = (231130573344661240398223344100357 : Int) * 82178501983928005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G036082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082F01LogValue.hi) - (1 : Rat))) = N3.frac (231130573344661240398223344100357) (180712436969083852335884533760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (16435700396785601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (564726365528387038549639168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (8150339286250000 : Int) * (791847833659 : Int) * (564726365528387038549639168 : Int) = (403364281712681424118046875 : Int) * 16435700396785601 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G036082Y * q11EdgeS003G036082F01AtanValue.hi) = N3.frac (403364281712681424118046875) (564726365528387038549639168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (180712436969083852335884533760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (564726365528387038549639168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (180712436969083852335884533760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((231130573344661240398223344100357 : Int) * 564726365528387038549639168 + (403364281712681424118046875 : Int) * 180712436969083852335884533760000) * (180712436969083852335884533760000 : Int) = (360207143492719296115998344100357 : Int) * 180712436969083852335884533760000 * 564726365528387038549639168 := rfl
  have hBridge77 : ((q11EdgeS003G036082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082F01AtanValue.hi)) = N3.frac (360207143492719296115998344100357) (180712436969083852335884533760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (180712436969083852335884533760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (2191614198335 : Int) * 180712436969083852335884533760000 ≤ (360207143491853468103455032058059 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 108087093197638258227071139446784 rfl
  have hInt80 : (360207143491853468103455032058059 : Int) * 1099511627776 < ((2191614198335 : Int)+1) * 180712436969083852335884533760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72625343771445594108813394313215 rfl
  have hBridge81 : (rdn ((q11EdgeS003G036082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082F01AtanValue.lo))) = N3.frac (2191614198335) 1099511627776 := root129_rdn_cert (2191614198335 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (180712436969083852335884533760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((2191614198341 : Int)-1) * 180712436969083852335884533760000 < (360207143492719296115998344100357 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156512875797774965877025414316031 rfl
  have hInt84 : (360207143492719296115998344100357 : Int) * 1099511627776 ≤ (2191614198341 : Int) * 180712436969083852335884533760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24199561171308886458859119443968 rfl
  have hBridge85 : (rup ((q11EdgeS003G036082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082F01AtanValue.hi))) = N3.frac (2191614198341) 1099511627776 := root129_rup_cert (2191614198341 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G036082F01.g.lo = N3.frac (2191614198335) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2191614198335 : Int) * 1099511627776 = (2191614198335 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G036082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082F01AtanValue.lo))) = q11EdgeS003G036082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G036082F01.g.hi = N3.frac (2191614198341) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2191614198341 : Int) * 1099511627776 = (2191614198341 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G036082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082F01AtanValue.hi))) = q11EdgeS003G036082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G036082F01.l.lo = N3.frac (2943024347143) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2943024347143 : Int) * 2199023255552 = (2943024347143 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082F01LogValue.lo) = q11EdgeS003G036082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G036082F01.l.hi = N3.frac (2943024347145) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2943024347145 : Int) * 2199023255552 = (2943024347145 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082F01LogValue.hi) = q11EdgeS003G036082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G036082F01.a.lo = N3.frac (1583695667315) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1583695667315 : Int) * 1099511627776 = (1583695667315 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G036082F01AtanValue.lo = q11EdgeS003G036082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G036082F01.a.hi = N3.frac (791847833659) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (791847833659 : Int) * 549755813888 = (791847833659 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G036082F01AtanValue.hi = q11EdgeS003G036082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G036082F01_exact : edge (q11EdgeS003G036082X + frequencyEdge 1) q11EdgeS003G036082Y = q11EdgeS003G036082F01 := by
  rw [q11EdgeS003G036082F01U_exact]
  exact q11EdgeS003G036082F01AtU_exact

end Li2Lean.P0.Q11Data
end
