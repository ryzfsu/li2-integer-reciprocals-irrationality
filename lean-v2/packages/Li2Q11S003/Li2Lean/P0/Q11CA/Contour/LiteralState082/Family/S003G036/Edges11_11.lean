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
def q11EdgeS003G036082F02U : Rat := ((392837418961834026149 : Rat) / 82178501983928005000)
def q11EdgeS003G036082F02LogArgument : Rat := ((155981938498620269664936542921995215770201 : Rat) / 6753306188322459053755329023280025000000)
def q11EdgeS003G036082F02AtanArgument : Rat := ((392837418961834026149 : Rat) / 40751696431250000000)
theorem q11EdgeS003G036082F02U_exact : q11EdgeS003G036082X + frequencyEdge 2 = q11EdgeS003G036082F02U := by
  have hBridge1 : q11EdgeS003G036082X = N3.frac (187391164002014013649) (82178501983928005000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187391164002014013649 : Int) * 2 + (5 : Int) * 82178501983928005000) * (82178501983928005000 : Int) = (392837418961834026149 : Int) * 82178501983928005000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G036082X + frequencyEdge 2) = N3.frac (392837418961834026149) (82178501983928005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G036082F02U = N3.frac (392837418961834026149) (82178501983928005000) := rfl
  have hInt9 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (392837418961834026149 : Int) * 82178501983928005000 = (392837418961834026149 : Int) * 82178501983928005000 := rfl
  have hBridge12 : (q11EdgeS003G036082X + frequencyEdge 2) = q11EdgeS003G036082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G036082F02LogArgument_exact : q11EdgeS003G036082F02U ^ 2 + q11EdgeS003G036082Y ^ 2 = q11EdgeS003G036082F02LogArgument := by
  have hBridge1 : q11EdgeS003G036082F02U = N3.frac (392837418961834026149) (82178501983928005000) := rfl
  have hInt2 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (392837418961834026149 : Int) * (392837418961834026149 : Int) * (6753306188322459053755329023280025000000 : Int) = (154321237736595515678959980421995215770201 : Int) * 82178501983928005000 * 82178501983928005000 := rfl
  have hBridge6 : (q11EdgeS003G036082F02U * q11EdgeS003G036082F02U) = N3.frac (154321237736595515678959980421995215770201) (6753306188322459053755329023280025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082F02U ^ 2) = (q11EdgeS003G036082F02U * q11EdgeS003G036082F02U) := pow_two q11EdgeS003G036082F02U
  have hBridge8 : (q11EdgeS003G036082F02U ^ 2) = N3.frac (154321237736595515678959980421995215770201) (6753306188322459053755329023280025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((154321237736595515678959980421995215770201 : Int) * 270132247532898362150213160931201 + (66428030480990159439062500000000 : Int) * 6753306188322459053755329023280025000000) * (6753306188322459053755329023280025000000 : Int) = (155981938498620269664936542921995215770201 : Int) * 6753306188322459053755329023280025000000 * 270132247532898362150213160931201 := rfl
  have hBridge21 : ((q11EdgeS003G036082F02U ^ 2) + (q11EdgeS003G036082Y ^ 2)) = N3.frac (155981938498620269664936542921995215770201) (6753306188322459053755329023280025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G036082F02LogArgument = N3.frac (155981938498620269664936542921995215770201) (6753306188322459053755329023280025000000) := rfl
  have hInt23 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (155981938498620269664936542921995215770201 : Int) * 6753306188322459053755329023280025000000 = (155981938498620269664936542921995215770201 : Int) * 6753306188322459053755329023280025000000 := rfl
  have hBridge26 : ((q11EdgeS003G036082F02U ^ 2) + (q11EdgeS003G036082Y ^ 2)) = q11EdgeS003G036082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G036082F02AtanArgument_exact : q11EdgeS003G036082F02U / q11EdgeS003G036082Y = q11EdgeS003G036082F02AtanArgument := by
  have hBridge1 : q11EdgeS003G036082F02U = N3.frac (392837418961834026149) (82178501983928005000) := rfl
  have hBridge2 : q11EdgeS003G036082Y = N3.frac (8150339286250000) (16435700396785601) := rfl
  have hInt3 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (16435700396785601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (40751696431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8150339286250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (392837418961834026149 : Int) * 16435700396785601 * (40751696431250000000 : Int) = (392837418961834026149 : Int) * 82178501983928005000 * (8150339286250000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G036082F02U / q11EdgeS003G036082Y) = N3.frac (392837418961834026149) (40751696431250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G036082F02AtanArgument = N3.frac (392837418961834026149) (40751696431250000000) := rfl
  have hInt10 : (40751696431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40751696431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (392837418961834026149 : Int) * 40751696431250000000 = (392837418961834026149 : Int) * 40751696431250000000 := rfl
  have hBridge13 : (q11EdgeS003G036082F02U / q11EdgeS003G036082Y) = q11EdgeS003G036082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G036082F02LogK : Int := 5
def q11EdgeS003G036082F02LogDown : Rat := ((793611076929 : Rat) / 1099511627776)
def q11EdgeS003G036082F02LogUp : Rat := ((396805538465 : Rat) / 549755813888)
def q11EdgeS003G036082F02LogY : Rat := ((-305900550847 : Rat) / 1893122704705)
theorem q11EdgeS003G036082F02LogK_exact : logRed q11EdgeS003G036082F02LogArgument = q11EdgeS003G036082F02LogK := by
  have hBridge1 : q11EdgeS003G036082F02LogArgument = N3.frac (155981938498620269664936542921995215770201) (6753306188322459053755329023280025000000) := rfl
  have hInt2 : (6753306188322459053755329023280025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1094056015701194052898282384980909269801 : Int) * 155981938498620269664936542921995215770201 + (-25269545522789316941972804299452594951309 : Int) * 6753306188322459053755329023280025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G036082F02LogArgument.num = (155981938498620269664936542921995215770201 : Int) ∧ q11EdgeS003G036082F02LogArgument.den = (6753306188322459053755329023280025000000 : Nat) := N3.canonical hInt2 (1094056015701194052898282384980909269801) (-25269545522789316941972804299452594951309) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 155981938498620269664936542921995215770201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (155981938498620269664936542921995215770201 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 155981938498620269664936542921995215770201 = 136 := N3.log2 hInt5 hInt6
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
  have hInt21 : (155981938498620269664936542921995215770201 : Int) * 1 * (108052899013159344860085264372480400000000 : Int) = (155981938498620269664936542921995215770201 : Int) * 6753306188322459053755329023280025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS003G036082F02LogArgument / pow2z (4 : Int)) = N3.frac (155981938498620269664936542921995215770201) (108052899013159344860085264372480400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (108052899013159344860085264372480400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 108052899013159344860085264372480399999999 rfl
  have hInt41 : (4 : Int) * 108052899013159344860085264372480400000000 < (155981938498620269664936542921995215770201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35734219443223429554468571276064047310602 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G036082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (136 : Int) - 132 = 4 := rfl
  have he : (Nat.log2 q11EdgeS003G036082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G036082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 155981938498620269664936542921995215770201 : Int) - (Nat.log2 6753306188322459053755329023280025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G036082F02LogArgument (4) he hBridge42
theorem q11EdgeS003G036082F02LogDown_exact : rdn (q11EdgeS003G036082F02LogArgument / pow2z q11EdgeS003G036082F02LogK) = q11EdgeS003G036082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G036082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G036082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G036082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082F02LogArgument = N3.frac (155981938498620269664936542921995215770201) (6753306188322459053755329023280025000000) := rfl
  have hInt10 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (216105798026318689720170528744960800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (155981938498620269664936542921995215770201 : Int) * 1 * (216105798026318689720170528744960800000000 : Int) = (155981938498620269664936542921995215770201 : Int) * 6753306188322459053755329023280025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082F02LogArgument / pow2z q11EdgeS003G036082F02LogK) = N3.frac (155981938498620269664936542921995215770201) (216105798026318689720170528744960800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (216105798026318689720170528744960800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (793611076929 : Int) * 216105798026318689720170528744960800000000 ≤ (155981938498620269664936542921995215770201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6156195217717449093359815288663864702976 rfl
  have hInt18 : (155981938498620269664936542921995215770201 : Int) * 1099511627776 < ((793611076929 : Int)+1) * 216105798026318689720170528744960800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 209949602808601240626810713456296935297023 rfl
  have hBridge19 : (rdn (q11EdgeS003G036082F02LogArgument / pow2z q11EdgeS003G036082F02LogK)) = N3.frac (793611076929) 1099511627776 := root129_rdn_cert (793611076929 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G036082F02LogDown = N3.frac (793611076929) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (793611076929 : Int) * 1099511627776 = (793611076929 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G036082F02LogArgument / pow2z q11EdgeS003G036082F02LogK)) = q11EdgeS003G036082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G036082F02LogUp_exact : rup (q11EdgeS003G036082F02LogArgument / pow2z q11EdgeS003G036082F02LogK) = q11EdgeS003G036082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G036082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G036082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G036082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082F02LogArgument = N3.frac (155981938498620269664936542921995215770201) (6753306188322459053755329023280025000000) := rfl
  have hInt10 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (216105798026318689720170528744960800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (155981938498620269664936542921995215770201 : Int) * 1 * (216105798026318689720170528744960800000000 : Int) = (155981938498620269664936542921995215770201 : Int) * 6753306188322459053755329023280025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082F02LogArgument / pow2z q11EdgeS003G036082F02LogK) = N3.frac (155981938498620269664936542921995215770201) (216105798026318689720170528744960800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (216105798026318689720170528744960800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((793611076930 : Int)-1) * 216105798026318689720170528744960800000000 < (155981938498620269664936542921995215770201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6156195217717449093359815288663864702975 rfl
  have hInt18 : (155981938498620269664936542921995215770201 : Int) * 1099511627776 ≤ (793611076930 : Int) * 216105798026318689720170528744960800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 209949602808601240626810713456296935297024 rfl
  have hBridge19 : (rup (q11EdgeS003G036082F02LogArgument / pow2z q11EdgeS003G036082F02LogK)) = N3.frac (793611076930) 1099511627776 := root129_rup_cert (793611076930 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G036082F02LogUp = N3.frac (396805538465) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (793611076930 : Int) * 549755813888 = (396805538465 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G036082F02LogArgument / pow2z q11EdgeS003G036082F02LogK)) = q11EdgeS003G036082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G036082F02LogY_exact : logCoordinate q11EdgeS003G036082F02LogDown = q11EdgeS003G036082F02LogY := by
  have hBridge1 : q11EdgeS003G036082F02LogDown = N3.frac (793611076929) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((793611076929 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-305900550847 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G036082F02LogDown - (1 : Rat)) = N3.frac (-305900550847) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((793611076929 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1893122704705 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G036082F02LogDown + (1 : Rat)) = N3.frac (1893122704705) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1893122704705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1893122704705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-305900550847 : Int) * 1099511627776 * (1893122704705 : Int) = (-305900550847 : Int) * 1099511627776 * (1893122704705 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G036082F02LogDown - (1 : Rat)) / (q11EdgeS003G036082F02LogDown + (1 : Rat))) = N3.frac (-305900550847) (1893122704705) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G036082F02LogDown = ((q11EdgeS003G036082F02LogDown - (1 : Rat)) / (q11EdgeS003G036082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G036082F02LogDown = N3.frac (-305900550847) (1893122704705) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G036082F02LogY = N3.frac (-305900550847) (1893122704705) := rfl
  have hInt23 : (1893122704705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1893122704705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-305900550847 : Int) * 1893122704705 = (-305900550847 : Int) * 1893122704705 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G036082F02LogDown = q11EdgeS003G036082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G036082F02LogH0 : Rat := ((413374910831529304393137013745347210630701538500489313786713291597789229342650833445450973025772349656438360099808616592710012 : Rat) / 409751805444036046199098240135337929276086765171750557033128060201531784252206124998502179220050334602979303140590047783203125)
def q11EdgeS003G036082F02LogH1 : Rat := ((38718671605872290722375862248997387768560120713177972595157886705556187490640640468091674793124908743 : Rat) / 114330827700297298955631470746379408674437039805281738617595603046152938290137960966959653835333203125)
def q11EdgeS003G036082F02LogH2 : Rat := ((6501680469900192399354269980052995291922023386831366465721549969550699689952 : Rat) / 31901111816871251124384015778596941958287119595493351935649349594232675203125)
def q11EdgeS003G036082F02LogH3 : Rat := ((1297973985709174995685090284985543387134463702481903 : Rat) / 8901194503902609821694281919514075065690684514483125)
def q11EdgeS003G036082F02LogH4 : Rat := ((40265225648841803212263956 : Rat) / 354807443931887888284565475)
def q11EdgeS003G036082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G036082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G036082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G036082F02LogP1 : Rat := ((93575147008498032417409 : Rat) / 3583913575069574629137025)
def q11EdgeS003G036082F02LogP2 : Rat := ((8756308137662018265411841623213334252406273281 : Rat) / 12844436513567979540684389494248304568096225850625)
def q11EdgeS003G036082F02LogP3 : Rat := ((819372821233430985913272155270326070469342383399246531305333115948929 : Rat) / 46033350385095600468086602855118242364050677626974533817675829140306890625)
def q11EdgeS003G036082F02LogP4 : Rat := ((76672932201686082617974937106735317181370289176429115197757448920106893643184499602854504961 : Rat) / 164979549351078353471329683616709103426316074755096303921494376689975379928049005724328504812890625)
def q11EdgeS003G036082F02LogP5 : Rat := ((7174680902345377892218880323494292845555675134839579920339226654570323503116527920351828749574847936230632813266049 : Rat) / 591272446528190542855841616356908988854382056524892578691382482253292617968551406924245568860101492933592068023939462890625)
def q11EdgeS003G036082F02LogP6 : Rat := ((671371820176032051927628159593636443290336066795190979912011291455590657576351872313907184068702677813971622092903664525680120868136247041 : Rat) / 2119069347676981267913810338957497260270357522583594058993549545387401649279838912915510809652638189494597449449576262871253482104429806855712890625)
theorem q11EdgeS003G036082F02LogH6_exact : hsum (q11EdgeS003G036082F02LogY ^ 2) 6 0 = q11EdgeS003G036082F02LogH6 := by
  have hBridge1 : q11EdgeS003G036082F02LogY = N3.frac (-305900550847) (1893122704705) := rfl
  have hInt2 : (1893122704705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893122704705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3583913575069574629137025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305900550847 : Int) * (-305900550847 : Int) * (3583913575069574629137025 : Int) = (93575147008498032417409 : Int) * 1893122704705 * 1893122704705 := rfl
  have hBridge6 : (q11EdgeS003G036082F02LogY * q11EdgeS003G036082F02LogY) = N3.frac (93575147008498032417409) (3583913575069574629137025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082F02LogY ^ 2) = (q11EdgeS003G036082F02LogY * q11EdgeS003G036082F02LogY) := pow_two q11EdgeS003G036082F02LogY
  have hBridge8 : (q11EdgeS003G036082F02LogY ^ 2) = N3.frac (93575147008498032417409) (3583913575069574629137025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G036082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G036082F02LogH5_exact : hsum (q11EdgeS003G036082F02LogY ^ 2) 5 1 = q11EdgeS003G036082F02LogH5 := by
  have hBridge1 : q11EdgeS003G036082F02LogY = N3.frac (-305900550847) (1893122704705) := rfl
  have hInt2 : (1893122704705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893122704705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3583913575069574629137025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305900550847 : Int) * (-305900550847 : Int) * (3583913575069574629137025 : Int) = (93575147008498032417409 : Int) * 1893122704705 * 1893122704705 := rfl
  have hBridge6 : (q11EdgeS003G036082F02LogY * q11EdgeS003G036082F02LogY) = N3.frac (93575147008498032417409) (3583913575069574629137025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082F02LogY ^ 2) = (q11EdgeS003G036082F02LogY * q11EdgeS003G036082F02LogY) := pow_two q11EdgeS003G036082F02LogY
  have hBridge8 : (q11EdgeS003G036082F02LogY ^ 2) = N3.frac (93575147008498032417409) (3583913575069574629137025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3583913575069574629137025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93575147008498032417409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3583913575069574629137025 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G036082F02LogY ^ 2) * q11EdgeS003G036082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G036082F02LogY ^ 2) * q11EdgeS003G036082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G036082F02LogY ^ 2) * q11EdgeS003G036082F02LogH6)) = q11EdgeS003G036082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082F02LogY ^ 2) 5 0 q11EdgeS003G036082F02LogH6 q11EdgeS003G036082F02LogH5 q11EdgeS003G036082F02LogH6_exact hBridge32
theorem q11EdgeS003G036082F02LogH4_exact : hsum (q11EdgeS003G036082F02LogY ^ 2) 4 2 = q11EdgeS003G036082F02LogH4 := by
  have hBridge1 : q11EdgeS003G036082F02LogY = N3.frac (-305900550847) (1893122704705) := rfl
  have hInt2 : (1893122704705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893122704705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3583913575069574629137025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305900550847 : Int) * (-305900550847 : Int) * (3583913575069574629137025 : Int) = (93575147008498032417409 : Int) * 1893122704705 * 1893122704705 := rfl
  have hBridge6 : (q11EdgeS003G036082F02LogY * q11EdgeS003G036082F02LogY) = N3.frac (93575147008498032417409) (3583913575069574629137025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082F02LogY ^ 2) = (q11EdgeS003G036082F02LogY * q11EdgeS003G036082F02LogY) := pow_two q11EdgeS003G036082F02LogY
  have hBridge8 : (q11EdgeS003G036082F02LogY ^ 2) = N3.frac (93575147008498032417409) (3583913575069574629137025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082F02LogH4 = N3.frac (40265225648841803212263956) (354807443931887888284565475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3583913575069574629137025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39423049325765320920507275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93575147008498032417409 : Int) * (1 : Int) * (39423049325765320920507275 : Int) = (93575147008498032417409 : Int) * 3583913575069574629137025 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G036082F02LogY ^ 2) * q11EdgeS003G036082F02LogH5) = N3.frac (93575147008498032417409) (39423049325765320920507275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39423049325765320920507275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (354807443931887888284565475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39423049325765320920507275 + (93575147008498032417409 : Int) * 9) * (354807443931887888284565475 : Int) = (40265225648841803212263956 : Int) * 9 * 39423049325765320920507275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G036082F02LogY ^ 2) * q11EdgeS003G036082F02LogH5)) = N3.frac (40265225648841803212263956) (354807443931887888284565475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (354807443931887888284565475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (354807443931887888284565475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40265225648841803212263956 : Int) * 354807443931887888284565475 = (40265225648841803212263956 : Int) * 354807443931887888284565475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G036082F02LogY ^ 2) * q11EdgeS003G036082F02LogH5)) = q11EdgeS003G036082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082F02LogY ^ 2) 4 1 q11EdgeS003G036082F02LogH5 q11EdgeS003G036082F02LogH4 q11EdgeS003G036082F02LogH5_exact hBridge32
theorem q11EdgeS003G036082F02LogH3_exact : hsum (q11EdgeS003G036082F02LogY ^ 2) 3 3 = q11EdgeS003G036082F02LogH3 := by
  have hBridge1 : q11EdgeS003G036082F02LogY = N3.frac (-305900550847) (1893122704705) := rfl
  have hInt2 : (1893122704705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893122704705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3583913575069574629137025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305900550847 : Int) * (-305900550847 : Int) * (3583913575069574629137025 : Int) = (93575147008498032417409 : Int) * 1893122704705 * 1893122704705 := rfl
  have hBridge6 : (q11EdgeS003G036082F02LogY * q11EdgeS003G036082F02LogY) = N3.frac (93575147008498032417409) (3583913575069574629137025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082F02LogY ^ 2) = (q11EdgeS003G036082F02LogY * q11EdgeS003G036082F02LogY) := pow_two q11EdgeS003G036082F02LogY
  have hBridge8 : (q11EdgeS003G036082F02LogY ^ 2) = N3.frac (93575147008498032417409) (3583913575069574629137025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082F02LogH3 = N3.frac (1297973985709174995685090284985543387134463702481903) (8901194503902609821694281919514075065690684514483125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082F02LogH4 = N3.frac (40265225648841803212263956) (354807443931887888284565475) := rfl
  have hInt19 : (3583913575069574629137025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (354807443931887888284565475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1271599214843229974527754559930582152241526359211875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93575147008498032417409 : Int) * (40265225648841803212263956 : Int) * (1271599214843229974527754559930582152241526359211875 : Int) = (3767824409420717308190817864994462127562477610004 : Int) * 3583913575069574629137025 * 354807443931887888284565475 := rfl
  have hBridge23 : ((q11EdgeS003G036082F02LogY ^ 2) * q11EdgeS003G036082F02LogH4) = N3.frac (3767824409420717308190817864994462127562477610004) (1271599214843229974527754559930582152241526359211875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1271599214843229974527754559930582152241526359211875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8901194503902609821694281919514075065690684514483125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1271599214843229974527754559930582152241526359211875 + (3767824409420717308190817864994462127562477610004 : Int) * 7) * (8901194503902609821694281919514075065690684514483125 : Int) = (1297973985709174995685090284985543387134463702481903 : Int) * 7 * 1271599214843229974527754559930582152241526359211875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G036082F02LogY ^ 2) * q11EdgeS003G036082F02LogH4)) = N3.frac (1297973985709174995685090284985543387134463702481903) (8901194503902609821694281919514075065690684514483125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8901194503902609821694281919514075065690684514483125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8901194503902609821694281919514075065690684514483125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1297973985709174995685090284985543387134463702481903 : Int) * 8901194503902609821694281919514075065690684514483125 = (1297973985709174995685090284985543387134463702481903 : Int) * 8901194503902609821694281919514075065690684514483125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G036082F02LogY ^ 2) * q11EdgeS003G036082F02LogH4)) = q11EdgeS003G036082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082F02LogY ^ 2) 3 2 q11EdgeS003G036082F02LogH4 q11EdgeS003G036082F02LogH3 q11EdgeS003G036082F02LogH4_exact hBridge32
theorem q11EdgeS003G036082F02LogH2_exact : hsum (q11EdgeS003G036082F02LogY ^ 2) 2 4 = q11EdgeS003G036082F02LogH2 := by
  have hBridge1 : q11EdgeS003G036082F02LogY = N3.frac (-305900550847) (1893122704705) := rfl
  have hInt2 : (1893122704705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893122704705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3583913575069574629137025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305900550847 : Int) * (-305900550847 : Int) * (3583913575069574629137025 : Int) = (93575147008498032417409 : Int) * 1893122704705 * 1893122704705 := rfl
  have hBridge6 : (q11EdgeS003G036082F02LogY * q11EdgeS003G036082F02LogY) = N3.frac (93575147008498032417409) (3583913575069574629137025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082F02LogY ^ 2) = (q11EdgeS003G036082F02LogY * q11EdgeS003G036082F02LogY) := pow_two q11EdgeS003G036082F02LogY
  have hBridge8 : (q11EdgeS003G036082F02LogY ^ 2) = N3.frac (93575147008498032417409) (3583913575069574629137025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082F02LogH2 = N3.frac (6501680469900192399354269980052995291922023386831366465721549969550699689952) (31901111816871251124384015778596941958287119595493351935649349594232675203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082F02LogH3 = N3.frac (1297973985709174995685090284985543387134463702481903) (8901194503902609821694281919514075065690684514483125) := rfl
  have hInt19 : (3583913575069574629137025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8901194503902609821694281919514075065690684514483125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (31901111816871251124384015778596941958287119595493351935649349594232675203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93575147008498032417409 : Int) * (1297973985709174995685090284985543387134463702481903 : Int) * (31901111816871251124384015778596941958287119595493351935649349594232675203125 : Int) = (121458106525942174477466824333606900264599467732696078591680050704164649327 : Int) * 3583913575069574629137025 * 8901194503902609821694281919514075065690684514483125 := rfl
  have hBridge23 : ((q11EdgeS003G036082F02LogY ^ 2) * q11EdgeS003G036082F02LogH3) = N3.frac (121458106525942174477466824333606900264599467732696078591680050704164649327) (31901111816871251124384015778596941958287119595493351935649349594232675203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31901111816871251124384015778596941958287119595493351935649349594232675203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31901111816871251124384015778596941958287119595493351935649349594232675203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 31901111816871251124384015778596941958287119595493351935649349594232675203125 + (121458106525942174477466824333606900264599467732696078591680050704164649327 : Int) * 5) * (31901111816871251124384015778596941958287119595493351935649349594232675203125 : Int) = (6501680469900192399354269980052995291922023386831366465721549969550699689952 : Int) * 5 * 31901111816871251124384015778596941958287119595493351935649349594232675203125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G036082F02LogY ^ 2) * q11EdgeS003G036082F02LogH3)) = N3.frac (6501680469900192399354269980052995291922023386831366465721549969550699689952) (31901111816871251124384015778596941958287119595493351935649349594232675203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31901111816871251124384015778596941958287119595493351935649349594232675203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31901111816871251124384015778596941958287119595493351935649349594232675203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6501680469900192399354269980052995291922023386831366465721549969550699689952 : Int) * 31901111816871251124384015778596941958287119595493351935649349594232675203125 = (6501680469900192399354269980052995291922023386831366465721549969550699689952 : Int) * 31901111816871251124384015778596941958287119595493351935649349594232675203125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G036082F02LogY ^ 2) * q11EdgeS003G036082F02LogH3)) = q11EdgeS003G036082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082F02LogY ^ 2) 2 3 q11EdgeS003G036082F02LogH3 q11EdgeS003G036082F02LogH2 q11EdgeS003G036082F02LogH3_exact hBridge32
theorem q11EdgeS003G036082F02LogH1_exact : hsum (q11EdgeS003G036082F02LogY ^ 2) 1 5 = q11EdgeS003G036082F02LogH1 := by
  have hBridge1 : q11EdgeS003G036082F02LogY = N3.frac (-305900550847) (1893122704705) := rfl
  have hInt2 : (1893122704705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893122704705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3583913575069574629137025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305900550847 : Int) * (-305900550847 : Int) * (3583913575069574629137025 : Int) = (93575147008498032417409 : Int) * 1893122704705 * 1893122704705 := rfl
  have hBridge6 : (q11EdgeS003G036082F02LogY * q11EdgeS003G036082F02LogY) = N3.frac (93575147008498032417409) (3583913575069574629137025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082F02LogY ^ 2) = (q11EdgeS003G036082F02LogY * q11EdgeS003G036082F02LogY) := pow_two q11EdgeS003G036082F02LogY
  have hBridge8 : (q11EdgeS003G036082F02LogY ^ 2) = N3.frac (93575147008498032417409) (3583913575069574629137025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082F02LogH1 = N3.frac (38718671605872290722375862248997387768560120713177972595157886705556187490640640468091674793124908743) (114330827700297298955631470746379408674437039805281738617595603046152938290137960966959653835333203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082F02LogH2 = N3.frac (6501680469900192399354269980052995291922023386831366465721549969550699689952) (31901111816871251124384015778596941958287119595493351935649349594232675203125) := rfl
  have hInt19 : (3583913575069574629137025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31901111816871251124384015778596941958287119595493351935649349594232675203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (114330827700297298955631470746379408674437039805281738617595603046152938290137960966959653835333203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93575147008498032417409 : Int) * (6501680469900192399354269980052995291922023386831366465721549969550699689952 : Int) * (114330827700297298955631470746379408674437039805281738617595603046152938290137960966959653835333203125 : Int) = (608395705773191070498705333537584877081107444750726389292685690171874727261320145771790181347174368 : Int) * 3583913575069574629137025 * 31901111816871251124384015778596941958287119595493351935649349594232675203125 := rfl
  have hBridge23 : ((q11EdgeS003G036082F02LogY ^ 2) * q11EdgeS003G036082F02LogH2) = N3.frac (608395705773191070498705333537584877081107444750726389292685690171874727261320145771790181347174368) (114330827700297298955631470746379408674437039805281738617595603046152938290137960966959653835333203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (114330827700297298955631470746379408674437039805281738617595603046152938290137960966959653835333203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (114330827700297298955631470746379408674437039805281738617595603046152938290137960966959653835333203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 114330827700297298955631470746379408674437039805281738617595603046152938290137960966959653835333203125 + (608395705773191070498705333537584877081107444750726389292685690171874727261320145771790181347174368 : Int) * 3) * (114330827700297298955631470746379408674437039805281738617595603046152938290137960966959653835333203125 : Int) = (38718671605872290722375862248997387768560120713177972595157886705556187490640640468091674793124908743 : Int) * 3 * 114330827700297298955631470746379408674437039805281738617595603046152938290137960966959653835333203125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G036082F02LogY ^ 2) * q11EdgeS003G036082F02LogH2)) = N3.frac (38718671605872290722375862248997387768560120713177972595157886705556187490640640468091674793124908743) (114330827700297298955631470746379408674437039805281738617595603046152938290137960966959653835333203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (114330827700297298955631470746379408674437039805281738617595603046152938290137960966959653835333203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (114330827700297298955631470746379408674437039805281738617595603046152938290137960966959653835333203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38718671605872290722375862248997387768560120713177972595157886705556187490640640468091674793124908743 : Int) * 114330827700297298955631470746379408674437039805281738617595603046152938290137960966959653835333203125 = (38718671605872290722375862248997387768560120713177972595157886705556187490640640468091674793124908743 : Int) * 114330827700297298955631470746379408674437039805281738617595603046152938290137960966959653835333203125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G036082F02LogY ^ 2) * q11EdgeS003G036082F02LogH2)) = q11EdgeS003G036082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082F02LogY ^ 2) 1 4 q11EdgeS003G036082F02LogH2 q11EdgeS003G036082F02LogH1 q11EdgeS003G036082F02LogH2_exact hBridge32
theorem q11EdgeS003G036082F02LogH0_exact : hsum (q11EdgeS003G036082F02LogY ^ 2) 0 6 = q11EdgeS003G036082F02LogH0 := by
  have hBridge1 : q11EdgeS003G036082F02LogY = N3.frac (-305900550847) (1893122704705) := rfl
  have hInt2 : (1893122704705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893122704705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3583913575069574629137025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305900550847 : Int) * (-305900550847 : Int) * (3583913575069574629137025 : Int) = (93575147008498032417409 : Int) * 1893122704705 * 1893122704705 := rfl
  have hBridge6 : (q11EdgeS003G036082F02LogY * q11EdgeS003G036082F02LogY) = N3.frac (93575147008498032417409) (3583913575069574629137025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082F02LogY ^ 2) = (q11EdgeS003G036082F02LogY * q11EdgeS003G036082F02LogY) := pow_two q11EdgeS003G036082F02LogY
  have hBridge8 : (q11EdgeS003G036082F02LogY ^ 2) = N3.frac (93575147008498032417409) (3583913575069574629137025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082F02LogH0 = N3.frac (413374910831529304393137013745347210630701538500489313786713291597789229342650833445450973025772349656438360099808616592710012) (409751805444036046199098240135337929276086765171750557033128060201531784252206124998502179220050334602979303140590047783203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082F02LogH1 = N3.frac (38718671605872290722375862248997387768560120713177972595157886705556187490640640468091674793124908743) (114330827700297298955631470746379408674437039805281738617595603046152938290137960966959653835333203125) := rfl
  have hInt19 : (3583913575069574629137025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (114330827700297298955631470746379408674437039805281738617595603046152938290137960966959653835333203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (409751805444036046199098240135337929276086765171750557033128060201531784252206124998502179220050334602979303140590047783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93575147008498032417409 : Int) * (38718671605872290722375862248997387768560120713177972595157886705556187490640640468091674793124908743 : Int) * (409751805444036046199098240135337929276086765171750557033128060201531784252206124998502179220050334602979303140590047783203125 : Int) = (3623105387493258194038773610009281354614773328738756753585231396257445090444708446948793805722015053459056959218568809506887 : Int) * 3583913575069574629137025 * 114330827700297298955631470746379408674437039805281738617595603046152938290137960966959653835333203125 := rfl
  have hBridge23 : ((q11EdgeS003G036082F02LogY ^ 2) * q11EdgeS003G036082F02LogH1) = N3.frac (3623105387493258194038773610009281354614773328738756753585231396257445090444708446948793805722015053459056959218568809506887) (409751805444036046199098240135337929276086765171750557033128060201531784252206124998502179220050334602979303140590047783203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (409751805444036046199098240135337929276086765171750557033128060201531784252206124998502179220050334602979303140590047783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (409751805444036046199098240135337929276086765171750557033128060201531784252206124998502179220050334602979303140590047783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 409751805444036046199098240135337929276086765171750557033128060201531784252206124998502179220050334602979303140590047783203125 + (3623105387493258194038773610009281354614773328738756753585231396257445090444708446948793805722015053459056959218568809506887 : Int) * 1) * (409751805444036046199098240135337929276086765171750557033128060201531784252206124998502179220050334602979303140590047783203125 : Int) = (413374910831529304393137013745347210630701538500489313786713291597789229342650833445450973025772349656438360099808616592710012 : Int) * 1 * 409751805444036046199098240135337929276086765171750557033128060201531784252206124998502179220050334602979303140590047783203125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G036082F02LogY ^ 2) * q11EdgeS003G036082F02LogH1)) = N3.frac (413374910831529304393137013745347210630701538500489313786713291597789229342650833445450973025772349656438360099808616592710012) (409751805444036046199098240135337929276086765171750557033128060201531784252206124998502179220050334602979303140590047783203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (409751805444036046199098240135337929276086765171750557033128060201531784252206124998502179220050334602979303140590047783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (409751805444036046199098240135337929276086765171750557033128060201531784252206124998502179220050334602979303140590047783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (413374910831529304393137013745347210630701538500489313786713291597789229342650833445450973025772349656438360099808616592710012 : Int) * 409751805444036046199098240135337929276086765171750557033128060201531784252206124998502179220050334602979303140590047783203125 = (413374910831529304393137013745347210630701538500489313786713291597789229342650833445450973025772349656438360099808616592710012 : Int) * 409751805444036046199098240135337929276086765171750557033128060201531784252206124998502179220050334602979303140590047783203125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G036082F02LogY ^ 2) * q11EdgeS003G036082F02LogH1)) = q11EdgeS003G036082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082F02LogY ^ 2) 0 5 q11EdgeS003G036082F02LogH1 q11EdgeS003G036082F02LogH0 q11EdgeS003G036082F02LogH1_exact hBridge32
theorem q11EdgeS003G036082F02LogP0_exact : (q11EdgeS003G036082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G036082F02LogP0 := by
  have hBridge1 : q11EdgeS003G036082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G036082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G036082F02LogP1_exact : (q11EdgeS003G036082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G036082F02LogP1 := by
  have hBridge1 : q11EdgeS003G036082F02LogP1 = N3.frac (93575147008498032417409) (3583913575069574629137025) := rfl
  have hBridge2 : q11EdgeS003G036082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G036082F02LogY = N3.frac (-305900550847) (1893122704705) := rfl
  have hInt4 : (1893122704705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893122704705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3583913575069574629137025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-305900550847 : Int) * (-305900550847 : Int) * (3583913575069574629137025 : Int) = (93575147008498032417409 : Int) * 1893122704705 * 1893122704705 := rfl
  have hBridge8 : (q11EdgeS003G036082F02LogY * q11EdgeS003G036082F02LogY) = N3.frac (93575147008498032417409) (3583913575069574629137025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082F02LogY ^ 2) = (q11EdgeS003G036082F02LogY * q11EdgeS003G036082F02LogY) := pow_two q11EdgeS003G036082F02LogY
  have hBridge10 : (q11EdgeS003G036082F02LogY ^ 2) = N3.frac (93575147008498032417409) (3583913575069574629137025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3583913575069574629137025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3583913575069574629137025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (93575147008498032417409 : Int) * (3583913575069574629137025 : Int) = (93575147008498032417409 : Int) * 1 * 3583913575069574629137025 := rfl
  have hBridge15 : (q11EdgeS003G036082F02LogP0 * (q11EdgeS003G036082F02LogY ^ 2)) = N3.frac (93575147008498032417409) (3583913575069574629137025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3583913575069574629137025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3583913575069574629137025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (93575147008498032417409 : Int) * 3583913575069574629137025 = (93575147008498032417409 : Int) * 3583913575069574629137025 := rfl
  have hBridge19 : (q11EdgeS003G036082F02LogP0 * (q11EdgeS003G036082F02LogY ^ 2)) = q11EdgeS003G036082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082F02LogY ^ 2) 0 q11EdgeS003G036082F02LogP0 q11EdgeS003G036082F02LogP1 q11EdgeS003G036082F02LogP0_exact hBridge19
theorem q11EdgeS003G036082F02LogP2_exact : (q11EdgeS003G036082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G036082F02LogP2 := by
  have hBridge1 : q11EdgeS003G036082F02LogP2 = N3.frac (8756308137662018265411841623213334252406273281) (12844436513567979540684389494248304568096225850625) := rfl
  have hBridge2 : q11EdgeS003G036082F02LogP1 = N3.frac (93575147008498032417409) (3583913575069574629137025) := rfl
  have hBridge3 : q11EdgeS003G036082F02LogY = N3.frac (-305900550847) (1893122704705) := rfl
  have hInt4 : (1893122704705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893122704705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3583913575069574629137025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-305900550847 : Int) * (-305900550847 : Int) * (3583913575069574629137025 : Int) = (93575147008498032417409 : Int) * 1893122704705 * 1893122704705 := rfl
  have hBridge8 : (q11EdgeS003G036082F02LogY * q11EdgeS003G036082F02LogY) = N3.frac (93575147008498032417409) (3583913575069574629137025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082F02LogY ^ 2) = (q11EdgeS003G036082F02LogY * q11EdgeS003G036082F02LogY) := pow_two q11EdgeS003G036082F02LogY
  have hBridge10 : (q11EdgeS003G036082F02LogY ^ 2) = N3.frac (93575147008498032417409) (3583913575069574629137025) := hBridge9.trans hBridge8
  have hInt11 : (3583913575069574629137025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3583913575069574629137025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12844436513567979540684389494248304568096225850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (93575147008498032417409 : Int) * (93575147008498032417409 : Int) * (12844436513567979540684389494248304568096225850625 : Int) = (8756308137662018265411841623213334252406273281 : Int) * 3583913575069574629137025 * 3583913575069574629137025 := rfl
  have hBridge15 : (q11EdgeS003G036082F02LogP1 * (q11EdgeS003G036082F02LogY ^ 2)) = N3.frac (8756308137662018265411841623213334252406273281) (12844436513567979540684389494248304568096225850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12844436513567979540684389494248304568096225850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12844436513567979540684389494248304568096225850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8756308137662018265411841623213334252406273281 : Int) * 12844436513567979540684389494248304568096225850625 = (8756308137662018265411841623213334252406273281 : Int) * 12844436513567979540684389494248304568096225850625 := rfl
  have hBridge19 : (q11EdgeS003G036082F02LogP1 * (q11EdgeS003G036082F02LogY ^ 2)) = q11EdgeS003G036082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082F02LogY ^ 2) 1 q11EdgeS003G036082F02LogP1 q11EdgeS003G036082F02LogP2 q11EdgeS003G036082F02LogP1_exact hBridge19
theorem q11EdgeS003G036082F02LogP3_exact : (q11EdgeS003G036082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G036082F02LogP3 := by
  have hBridge1 : q11EdgeS003G036082F02LogP3 = N3.frac (819372821233430985913272155270326070469342383399246531305333115948929) (46033350385095600468086602855118242364050677626974533817675829140306890625) := rfl
  have hBridge2 : q11EdgeS003G036082F02LogP2 = N3.frac (8756308137662018265411841623213334252406273281) (12844436513567979540684389494248304568096225850625) := rfl
  have hBridge3 : q11EdgeS003G036082F02LogY = N3.frac (-305900550847) (1893122704705) := rfl
  have hInt4 : (1893122704705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893122704705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3583913575069574629137025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-305900550847 : Int) * (-305900550847 : Int) * (3583913575069574629137025 : Int) = (93575147008498032417409 : Int) * 1893122704705 * 1893122704705 := rfl
  have hBridge8 : (q11EdgeS003G036082F02LogY * q11EdgeS003G036082F02LogY) = N3.frac (93575147008498032417409) (3583913575069574629137025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082F02LogY ^ 2) = (q11EdgeS003G036082F02LogY * q11EdgeS003G036082F02LogY) := pow_two q11EdgeS003G036082F02LogY
  have hBridge10 : (q11EdgeS003G036082F02LogY ^ 2) = N3.frac (93575147008498032417409) (3583913575069574629137025) := hBridge9.trans hBridge8
  have hInt11 : (12844436513567979540684389494248304568096225850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3583913575069574629137025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (46033350385095600468086602855118242364050677626974533817675829140306890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8756308137662018265411841623213334252406273281 : Int) * (93575147008498032417409 : Int) * (46033350385095600468086602855118242364050677626974533817675829140306890625 : Int) = (819372821233430985913272155270326070469342383399246531305333115948929 : Int) * 12844436513567979540684389494248304568096225850625 * 3583913575069574629137025 := rfl
  have hBridge15 : (q11EdgeS003G036082F02LogP2 * (q11EdgeS003G036082F02LogY ^ 2)) = N3.frac (819372821233430985913272155270326070469342383399246531305333115948929) (46033350385095600468086602855118242364050677626974533817675829140306890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46033350385095600468086602855118242364050677626974533817675829140306890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (46033350385095600468086602855118242364050677626974533817675829140306890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (819372821233430985913272155270326070469342383399246531305333115948929 : Int) * 46033350385095600468086602855118242364050677626974533817675829140306890625 = (819372821233430985913272155270326070469342383399246531305333115948929 : Int) * 46033350385095600468086602855118242364050677626974533817675829140306890625 := rfl
  have hBridge19 : (q11EdgeS003G036082F02LogP2 * (q11EdgeS003G036082F02LogY ^ 2)) = q11EdgeS003G036082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082F02LogY ^ 2) 2 q11EdgeS003G036082F02LogP2 q11EdgeS003G036082F02LogP3 q11EdgeS003G036082F02LogP2_exact hBridge19
theorem q11EdgeS003G036082F02LogP4_exact : (q11EdgeS003G036082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G036082F02LogP4 := by
  have hBridge1 : q11EdgeS003G036082F02LogP4 = N3.frac (76672932201686082617974937106735317181370289176429115197757448920106893643184499602854504961) (164979549351078353471329683616709103426316074755096303921494376689975379928049005724328504812890625) := rfl
  have hBridge2 : q11EdgeS003G036082F02LogP3 = N3.frac (819372821233430985913272155270326070469342383399246531305333115948929) (46033350385095600468086602855118242364050677626974533817675829140306890625) := rfl
  have hBridge3 : q11EdgeS003G036082F02LogY = N3.frac (-305900550847) (1893122704705) := rfl
  have hInt4 : (1893122704705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893122704705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3583913575069574629137025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-305900550847 : Int) * (-305900550847 : Int) * (3583913575069574629137025 : Int) = (93575147008498032417409 : Int) * 1893122704705 * 1893122704705 := rfl
  have hBridge8 : (q11EdgeS003G036082F02LogY * q11EdgeS003G036082F02LogY) = N3.frac (93575147008498032417409) (3583913575069574629137025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082F02LogY ^ 2) = (q11EdgeS003G036082F02LogY * q11EdgeS003G036082F02LogY) := pow_two q11EdgeS003G036082F02LogY
  have hBridge10 : (q11EdgeS003G036082F02LogY ^ 2) = N3.frac (93575147008498032417409) (3583913575069574629137025) := hBridge9.trans hBridge8
  have hInt11 : (46033350385095600468086602855118242364050677626974533817675829140306890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3583913575069574629137025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (164979549351078353471329683616709103426316074755096303921494376689975379928049005724328504812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (819372821233430985913272155270326070469342383399246531305333115948929 : Int) * (93575147008498032417409 : Int) * (164979549351078353471329683616709103426316074755096303921494376689975379928049005724328504812890625 : Int) = (76672932201686082617974937106735317181370289176429115197757448920106893643184499602854504961 : Int) * 46033350385095600468086602855118242364050677626974533817675829140306890625 * 3583913575069574629137025 := rfl
  have hBridge15 : (q11EdgeS003G036082F02LogP3 * (q11EdgeS003G036082F02LogY ^ 2)) = N3.frac (76672932201686082617974937106735317181370289176429115197757448920106893643184499602854504961) (164979549351078353471329683616709103426316074755096303921494376689975379928049005724328504812890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (164979549351078353471329683616709103426316074755096303921494376689975379928049005724328504812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (164979549351078353471329683616709103426316074755096303921494376689975379928049005724328504812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (76672932201686082617974937106735317181370289176429115197757448920106893643184499602854504961 : Int) * 164979549351078353471329683616709103426316074755096303921494376689975379928049005724328504812890625 = (76672932201686082617974937106735317181370289176429115197757448920106893643184499602854504961 : Int) * 164979549351078353471329683616709103426316074755096303921494376689975379928049005724328504812890625 := rfl
  have hBridge19 : (q11EdgeS003G036082F02LogP3 * (q11EdgeS003G036082F02LogY ^ 2)) = q11EdgeS003G036082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082F02LogY ^ 2) 3 q11EdgeS003G036082F02LogP3 q11EdgeS003G036082F02LogP4 q11EdgeS003G036082F02LogP3_exact hBridge19
theorem q11EdgeS003G036082F02LogP5_exact : (q11EdgeS003G036082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G036082F02LogP5 := by
  have hBridge1 : q11EdgeS003G036082F02LogP5 = N3.frac (7174680902345377892218880323494292845555675134839579920339226654570323503116527920351828749574847936230632813266049) (591272446528190542855841616356908988854382056524892578691382482253292617968551406924245568860101492933592068023939462890625) := rfl
  have hBridge2 : q11EdgeS003G036082F02LogP4 = N3.frac (76672932201686082617974937106735317181370289176429115197757448920106893643184499602854504961) (164979549351078353471329683616709103426316074755096303921494376689975379928049005724328504812890625) := rfl
  have hBridge3 : q11EdgeS003G036082F02LogY = N3.frac (-305900550847) (1893122704705) := rfl
  have hInt4 : (1893122704705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893122704705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3583913575069574629137025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-305900550847 : Int) * (-305900550847 : Int) * (3583913575069574629137025 : Int) = (93575147008498032417409 : Int) * 1893122704705 * 1893122704705 := rfl
  have hBridge8 : (q11EdgeS003G036082F02LogY * q11EdgeS003G036082F02LogY) = N3.frac (93575147008498032417409) (3583913575069574629137025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082F02LogY ^ 2) = (q11EdgeS003G036082F02LogY * q11EdgeS003G036082F02LogY) := pow_two q11EdgeS003G036082F02LogY
  have hBridge10 : (q11EdgeS003G036082F02LogY ^ 2) = N3.frac (93575147008498032417409) (3583913575069574629137025) := hBridge9.trans hBridge8
  have hInt11 : (164979549351078353471329683616709103426316074755096303921494376689975379928049005724328504812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3583913575069574629137025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (591272446528190542855841616356908988854382056524892578691382482253292617968551406924245568860101492933592068023939462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (76672932201686082617974937106735317181370289176429115197757448920106893643184499602854504961 : Int) * (93575147008498032417409 : Int) * (591272446528190542855841616356908988854382056524892578691382482253292617968551406924245568860101492933592068023939462890625 : Int) = (7174680902345377892218880323494292845555675134839579920339226654570323503116527920351828749574847936230632813266049 : Int) * 164979549351078353471329683616709103426316074755096303921494376689975379928049005724328504812890625 * 3583913575069574629137025 := rfl
  have hBridge15 : (q11EdgeS003G036082F02LogP4 * (q11EdgeS003G036082F02LogY ^ 2)) = N3.frac (7174680902345377892218880323494292845555675134839579920339226654570323503116527920351828749574847936230632813266049) (591272446528190542855841616356908988854382056524892578691382482253292617968551406924245568860101492933592068023939462890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (591272446528190542855841616356908988854382056524892578691382482253292617968551406924245568860101492933592068023939462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (591272446528190542855841616356908988854382056524892578691382482253292617968551406924245568860101492933592068023939462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7174680902345377892218880323494292845555675134839579920339226654570323503116527920351828749574847936230632813266049 : Int) * 591272446528190542855841616356908988854382056524892578691382482253292617968551406924245568860101492933592068023939462890625 = (7174680902345377892218880323494292845555675134839579920339226654570323503116527920351828749574847936230632813266049 : Int) * 591272446528190542855841616356908988854382056524892578691382482253292617968551406924245568860101492933592068023939462890625 := rfl
  have hBridge19 : (q11EdgeS003G036082F02LogP4 * (q11EdgeS003G036082F02LogY ^ 2)) = q11EdgeS003G036082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082F02LogY ^ 2) 4 q11EdgeS003G036082F02LogP4 q11EdgeS003G036082F02LogP5 q11EdgeS003G036082F02LogP4_exact hBridge19
theorem q11EdgeS003G036082F02LogP6_exact : (q11EdgeS003G036082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G036082F02LogP6 := by
  have hBridge1 : q11EdgeS003G036082F02LogP6 = N3.frac (671371820176032051927628159593636443290336066795190979912011291455590657576351872313907184068702677813971622092903664525680120868136247041) (2119069347676981267913810338957497260270357522583594058993549545387401649279838912915510809652638189494597449449576262871253482104429806855712890625) := rfl
  have hBridge2 : q11EdgeS003G036082F02LogP5 = N3.frac (7174680902345377892218880323494292845555675134839579920339226654570323503116527920351828749574847936230632813266049) (591272446528190542855841616356908988854382056524892578691382482253292617968551406924245568860101492933592068023939462890625) := rfl
  have hBridge3 : q11EdgeS003G036082F02LogY = N3.frac (-305900550847) (1893122704705) := rfl
  have hInt4 : (1893122704705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893122704705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3583913575069574629137025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-305900550847 : Int) * (-305900550847 : Int) * (3583913575069574629137025 : Int) = (93575147008498032417409 : Int) * 1893122704705 * 1893122704705 := rfl
  have hBridge8 : (q11EdgeS003G036082F02LogY * q11EdgeS003G036082F02LogY) = N3.frac (93575147008498032417409) (3583913575069574629137025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082F02LogY ^ 2) = (q11EdgeS003G036082F02LogY * q11EdgeS003G036082F02LogY) := pow_two q11EdgeS003G036082F02LogY
  have hBridge10 : (q11EdgeS003G036082F02LogY ^ 2) = N3.frac (93575147008498032417409) (3583913575069574629137025) := hBridge9.trans hBridge8
  have hInt11 : (591272446528190542855841616356908988854382056524892578691382482253292617968551406924245568860101492933592068023939462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3583913575069574629137025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2119069347676981267913810338957497260270357522583594058993549545387401649279838912915510809652638189494597449449576262871253482104429806855712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7174680902345377892218880323494292845555675134839579920339226654570323503116527920351828749574847936230632813266049 : Int) * (93575147008498032417409 : Int) * (2119069347676981267913810338957497260270357522583594058993549545387401649279838912915510809652638189494597449449576262871253482104429806855712890625 : Int) = (671371820176032051927628159593636443290336066795190979912011291455590657576351872313907184068702677813971622092903664525680120868136247041 : Int) * 591272446528190542855841616356908988854382056524892578691382482253292617968551406924245568860101492933592068023939462890625 * 3583913575069574629137025 := rfl
  have hBridge15 : (q11EdgeS003G036082F02LogP5 * (q11EdgeS003G036082F02LogY ^ 2)) = N3.frac (671371820176032051927628159593636443290336066795190979912011291455590657576351872313907184068702677813971622092903664525680120868136247041) (2119069347676981267913810338957497260270357522583594058993549545387401649279838912915510809652638189494597449449576262871253482104429806855712890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2119069347676981267913810338957497260270357522583594058993549545387401649279838912915510809652638189494597449449576262871253482104429806855712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2119069347676981267913810338957497260270357522583594058993549545387401649279838912915510809652638189494597449449576262871253482104429806855712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (671371820176032051927628159593636443290336066795190979912011291455590657576351872313907184068702677813971622092903664525680120868136247041 : Int) * 2119069347676981267913810338957497260270357522583594058993549545387401649279838912915510809652638189494597449449576262871253482104429806855712890625 = (671371820176032051927628159593636443290336066795190979912011291455590657576351872313907184068702677813971622092903664525680120868136247041 : Int) * 2119069347676981267913810338957497260270357522583594058993549545387401649279838912915510809652638189494597449449576262871253482104429806855712890625 := rfl
  have hBridge19 : (q11EdgeS003G036082F02LogP5 * (q11EdgeS003G036082F02LogY ^ 2)) = q11EdgeS003G036082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082F02LogY ^ 2) 5 q11EdgeS003G036082F02LogP5 q11EdgeS003G036082F02LogP6 q11EdgeS003G036082F02LogP5_exact hBridge19
def q11EdgeS003G036082F02LogPositive : QI := ⟨((3452145487849 : Rat) / 1099511627776), ((1726072744041 : Rat) / 549755813888)⟩
theorem q11EdgeS003G036082F02LogPositive_exact : logPos q11EdgeS003G036082F02LogArgument q11EdgeS003G036082F02LogK = q11EdgeS003G036082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G036082F02LogArgument q11EdgeS003G036082F02LogK q11EdgeS003G036082F02LogDown q11EdgeS003G036082F02LogUp q11EdgeS003G036082F02LogY q11EdgeS003G036082F02LogH0 q11EdgeS003G036082F02LogP6 q11EdgeS003G036082F02LogPositive
    q11EdgeS003G036082F02LogDown_exact q11EdgeS003G036082F02LogUp_exact q11EdgeS003G036082F02LogY_exact q11EdgeS003G036082F02LogH0_exact q11EdgeS003G036082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082F02LogDown = N3.frac (793611076929) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G036082F02LogUp = N3.frac (396805538465) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G036082F02LogY = N3.frac (-305900550847) (1893122704705) := rfl
  have hBridge7 : q11EdgeS003G036082F02LogH0 = N3.frac (413374910831529304393137013745347210630701538500489313786713291597789229342650833445450973025772349656438360099808616592710012) (409751805444036046199098240135337929276086765171750557033128060201531784252206124998502179220050334602979303140590047783203125) := rfl
  have hBridge8 : q11EdgeS003G036082F02LogP6 = N3.frac (671371820176032051927628159593636443290336066795190979912011291455590657576351872313907184068702677813971622092903664525680120868136247041) (2119069347676981267913810338957497260270357522583594058993549545387401649279838912915510809652638189494597449449576262871253482104429806855712890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (793611076929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 793611076928 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G036082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1893122704705 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1893122704704 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-305900550847 : Int) * 1 < (0 : Int) * 1893122704705 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 305900550846 rfl
  have hBridge16 : q11EdgeS003G036082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G036082F02LogY) = N3.frac (305900550847) (1893122704705) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-305900550847) (1893122704705))
  have hInt18 : (1893122704705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (409751805444036046199098240135337929276086765171750557033128060201531784252206124998502179220050334602979303140590047783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (775710446179970463291951195297016525920319379560198608390145753615353918787560985220331759598898336809832430712649932128942689468408203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-305900550847 : Int) * (413374910831529304393137013745347210630701538500489313786713291597789229342650833445450973025772349656438360099808616592710012 : Int) * (775710446179970463291951195297016525920319379560198608390145753615353918787560985220331759598898336809832430712649932128942689468408203125 : Int) = (-126451612929694321029283349551046322315206534917350059466392627369420262023320505662147103574915900087525985554632801714987016915331980164 : Int) * 1893122704705 * 409751805444036046199098240135337929276086765171750557033128060201531784252206124998502179220050334602979303140590047783203125 := rfl
  have hBridge22 : (q11EdgeS003G036082F02LogY * q11EdgeS003G036082F02LogH0) = N3.frac (-126451612929694321029283349551046322315206534917350059466392627369420262023320505662147103574915900087525985554632801714987016915331980164) (775710446179970463291951195297016525920319379560198608390145753615353918787560985220331759598898336809832430712649932128942689468408203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (775710446179970463291951195297016525920319379560198608390145753615353918787560985220331759598898336809832430712649932128942689468408203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (775710446179970463291951195297016525920319379560198608390145753615353918787560985220331759598898336809832430712649932128942689468408203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-126451612929694321029283349551046322315206534917350059466392627369420262023320505662147103574915900087525985554632801714987016915331980164 : Int) * (775710446179970463291951195297016525920319379560198608390145753615353918787560985220331759598898336809832430712649932128942689468408203125 : Int) = (-252903225859388642058566699102092644630413069834700118932785254738840524046641011324294207149831800175051971109265603429974033830663960328 : Int) * 1 * 775710446179970463291951195297016525920319379560198608390145753615353918787560985220331759598898336809832430712649932128942689468408203125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G036082F02LogY * q11EdgeS003G036082F02LogH0)) = N3.frac (-252903225859388642058566699102092644630413069834700118932785254738840524046641011324294207149831800175051971109265603429974033830663960328) (775710446179970463291951195297016525920319379560198608390145753615353918787560985220331759598898336809832430712649932128942689468408203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1893122704705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2119069347676981267913810338957497260270357522583594058993549545387401649279838912915510809652638189494597449449576262871253482104429806855712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4011658294931706786582612861709610043400646572690796704421637845512220967316826458245318781116266830834786640487176328282993461235187471216507939180933837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (305900550847 : Int) * (671371820176032051927628159593636443290336066795190979912011291455590657576351872313907184068702677813971622092903664525680120868136247041 : Int) * (4011658294931706786582612861709610043400646572690796704421637845512220967316826458245318781116266830834786640487176328282993461235187471216507939180933837890625 : Int) = (205373009615001233191389162197882215678367679984400306685649965647949046590352991701524016105446771835957884991045345988110441950880417820089173793727 : Int) * 1893122704705 * 2119069347676981267913810338957497260270357522583594058993549545387401649279838912915510809652638189494597449449576262871253482104429806855712890625 := rfl
  have hBridge32 : ((-q11EdgeS003G036082F02LogY) * q11EdgeS003G036082F02LogP6) = N3.frac (205373009615001233191389162197882215678367679984400306685649965647949046590352991701524016105446771835957884991045345988110441950880417820089173793727) (4011658294931706786582612861709610043400646572690796704421637845512220967316826458245318781116266830834786640487176328282993461235187471216507939180933837890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1893122704705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1893122704705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3583913575069574629137025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-305900550847 : Int) * (-305900550847 : Int) * (3583913575069574629137025 : Int) = (93575147008498032417409 : Int) * 1893122704705 * 1893122704705 := rfl
  have hBridge37 : (q11EdgeS003G036082F02LogY * q11EdgeS003G036082F02LogY) = N3.frac (93575147008498032417409) (3583913575069574629137025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G036082F02LogY ^ 2) = (q11EdgeS003G036082F02LogY * q11EdgeS003G036082F02LogY) := pow_two q11EdgeS003G036082F02LogY
  have hBridge39 : (q11EdgeS003G036082F02LogY ^ 2) = N3.frac (93575147008498032417409) (3583913575069574629137025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3583913575069574629137025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3583913575069574629137025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3583913575069574629137025 - (93575147008498032417409 : Int) * 1) * (3583913575069574629137025 : Int) = (3490338428061076596719616 : Int) * 1 * 3583913575069574629137025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G036082F02LogY ^ 2)) = N3.frac (3490338428061076596719616) (3583913575069574629137025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4011658294931706786582612861709610043400646572690796704421637845512220967316826458245318781116266830834786640487176328282993461235187471216507939180933837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3583913575069574629137025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3906914833117394611869246879887980681515039720383687823130294948182812031622768993414913687126675889235137599473212660261644165245363909766715487027200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3490338428061076596719616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (205373009615001233191389162197882215678367679984400306685649965647949046590352991701524016105446771835957884991045345988110441950880417820089173793727 : Int) * 3583913575069574629137025 * (3906914833117394611869246879887980681515039720383687823130294948182812031622768993414913687126675889235137599473212660261644165245363909766715487027200000000000 : Int) = (205373009615001233191389162197882215678367679984400306685649965647949046590352991701524016105446771835957884991045345988110441950880417820089173793727 : Int) * 4011658294931706786582612861709610043400646572690796704421637845512220967316826458245318781116266830834786640487176328282993461235187471216507939180933837890625 * (3490338428061076596719616 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G036082F02LogY) * q11EdgeS003G036082F02LogP6) / ((1 : Rat) - (q11EdgeS003G036082F02LogY ^ 2))) = N3.frac (205373009615001233191389162197882215678367679984400306685649965647949046590352991701524016105446771835957884991045345988110441950880417820089173793727) (3906914833117394611869246879887980681515039720383687823130294948182812031622768993414913687126675889235137599473212660261644165245363909766715487027200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3906914833117394611869246879887980681515039720383687823130294948182812031622768993414913687126675889235137599473212660261644165245363909766715487027200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1953457416558697305934623439943990340757519860191843911565147474091406015811384496707456843563337944617568799736606330130822082622681954883357743513600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (205373009615001233191389162197882215678367679984400306685649965647949046590352991701524016105446771835957884991045345988110441950880417820089173793727 : Int) * (1953457416558697305934623439943990340757519860191843911565147474091406015811384496707456843563337944617568799736606330130822082622681954883357743513600000000000 : Int) = (205373009615001233191389162197882215678367679984400306685649965647949046590352991701524016105446771835957884991045345988110441950880417820089173793727 : Int) * 1 * 3906914833117394611869246879887980681515039720383687823130294948182812031622768993414913687126675889235137599473212660261644165245363909766715487027200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G036082F02LogY) * q11EdgeS003G036082F02LogP6) / ((1 : Rat) - (q11EdgeS003G036082F02LogY ^ 2)))) = N3.frac (205373009615001233191389162197882215678367679984400306685649965647949046590352991701524016105446771835957884991045345988110441950880417820089173793727) (1953457416558697305934623439943990340757519860191843911565147474091406015811384496707456843563337944617568799736606330130822082622681954883357743513600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS003G036082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G036082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G036082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G036082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((396805538465 : Int) * 1099511627776 - (793611076929 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G036082F02LogUp - q11EdgeS003G036082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (793611076929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (793611076929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (793611076929 : Int) = (1 : Int) * 1099511627776 * (793611076929 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G036082F02LogUp - q11EdgeS003G036082F02LogDown) / q11EdgeS003G036082F02LogDown) = N3.frac (1) (793611076929) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (775710446179970463291951195297016525920319379560198608390145753615353918787560985220331759598898336809832430712649932128942689468408203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1953457416558697305934623439943990340757519860191843911565147474091406015811384496707456843563337944617568799736606330130822082622681954883357743513600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (8204521149546528684925418447764759431181583412805744428573619391183905266407814886171318742966019367393788958893746586549452747015264210510102522757120000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-252903225859388642058566699102092644630413069834700118932785254738840524046641011324294207149831800175051971109265603429974033830663960328 : Int) * 1953457416558697305934623439943990340757519860191843911565147474091406015811384496707456843563337944617568799736606330130822082622681954883357743513600000000000 - (205373009615001233191389162197882215678367679984400306685649965647949046590352991701524016105446771835957884991045345988110441950880417820089173793727 : Int) * 775710446179970463291951195297016525920319379560198608390145753615353918787560985220331759598898336809832430712649932128942689468408203125) * (8204521149546528684925418447764759431181583412805744428573619391183905266407814886171318742966019367393788958893746586549452747015264210510102522757120000000000 : Int) = (-2674902569946305944318327049571036167392948348604344988980068625334643256291160626636263419543016765120982230072820879821364585515192584436473130086193802549999 : Int) * 775710446179970463291951195297016525920319379560198608390145753615353918787560985220331759598898336809832430712649932128942689468408203125 * 1953457416558697305934623439943990340757519860191843911565147474091406015811384496707456843563337944617568799736606330130822082622681954883357743513600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G036082F02LogY * q11EdgeS003G036082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G036082F02LogY) * q11EdgeS003G036082F02LogP6) / ((1 : Rat) - (q11EdgeS003G036082F02LogY ^ 2))))) = N3.frac (-2674902569946305944318327049571036167392948348604344988980068625334643256291160626636263419543016765120982230072820879821364585515192584436473130086193802549999) (8204521149546528684925418447764759431181583412805744428573619391183905266407814886171318742966019367393788958893746586549452747015264210510102522757120000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G036082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (8204521149546528684925418447764759431181583412805744428573619391183905266407814886171318742966019367393788958893746586549452747015264210510102522757120000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (80122276851040319188724789528952728820132650515681097935289251867030324867263817247766784599277532884704970301696744009271999482570939555762719948800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-2674902569946305944318327049571036167392948348604344988980068625334643256291160626636263419543016765120982230072820879821364585515192584436473130086193802549999 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 8204521149546528684925418447764759431181583412805744428573619391183905266407814886171318742966019367393788958893746586549452747015264210510102522757120000000000) * (80122276851040319188724789528952728820132650515681097935289251867030324867263817247766784599277532884704970301696744009271999482570939555762719948800000000000000000000 : Int) = (251560556087077958085090255429333135054939795533288539192676239379794497631814281705740118271655054458556226921381931133245283762971981268661720738224139302794338004873 : Int) * 8204521149546528684925418447764759431181583412805744428573619391183905266407814886171318742966019367393788958893746586549452747015264210510102522757120000000000 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G036082F02LogY * q11EdgeS003G036082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G036082F02LogY) * q11EdgeS003G036082F02LogP6) / ((1 : Rat) - (q11EdgeS003G036082F02LogY ^ 2))))) + ((q11EdgeS003G036082F02LogK : Rat) * L2.lo)) = N3.frac (251560556087077958085090255429333135054939795533288539192676239379794497631814281705740118271655054458556226921381931133245283762971981268661720738224139302794338004873) (80122276851040319188724789528952728820132650515681097935289251867030324867263817247766784599277532884704970301696744009271999482570939555762719948800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (775710446179970463291951195297016525920319379560198608390145753615353918787560985220331759598898336809832430712649932128942689468408203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1953457416558697305934623439943990340757519860191843911565147474091406015811384496707456843563337944617568799736606330130822082622681954883357743513600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (41022605747732643424627092238823797155907917064028722142868096955919526332039074430856593714830096836968944794468732932747263735076321052550512613785600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-252903225859388642058566699102092644630413069834700118932785254738840524046641011324294207149831800175051971109265603429974033830663960328 : Int) * 1953457416558697305934623439943990340757519860191843911565147474091406015811384496707456843563337944617568799736606330130822082622681954883357743513600000000000 + (205373009615001233191389162197882215678367679984400306685649965647949046590352991701524016105446771835957884991045345988110441950880417820089173793727 : Int) * 775710446179970463291951195297016525920319379560198608390145753615353918787560985220331759598898336809832430712649932128942689468408203125) * (41022605747732643424627092238823797155907917064028722142868096955919526332039074430856593714830096836968944794468732932747263735076321052550512613785600000000000 : Int) = (-13374512841105863317761583453816836024653688684530282385555530245875917724241943176386491446251075149176146733253873229482918396075324360245388101987223713413461 : Int) * 775710446179970463291951195297016525920319379560198608390145753615353918787560985220331759598898336809832430712649932128942689468408203125 * 1953457416558697305934623439943990340757519860191843911565147474091406015811384496707456843563337944617568799736606330130822082622681954883357743513600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G036082F02LogY * q11EdgeS003G036082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G036082F02LogY) * q11EdgeS003G036082F02LogP6) / ((1 : Rat) - (q11EdgeS003G036082F02LogY ^ 2))))) = N3.frac (-13374512841105863317761583453816836024653688684530282385555530245875917724241943176386491446251075149176146733253873229482918396075324360245388101987223713413461) (41022605747732643424627092238823797155907917064028722142868096955919526332039074430856593714830096836968944794468732932747263735076321052550512613785600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (41022605747732643424627092238823797155907917064028722142868096955919526332039074430856593714830096836968944794468732932747263735076321052550512613785600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (793611076929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (3729327795248422129511553839893072468718901551275338376624372450538138757458097675532417610439099712451722254042612084795205794097847368413682964889600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-13374512841105863317761583453816836024653688684530282385555530245875917724241943176386491446251075149176146733253873229482918396075324360245388101987223713413461 : Int) * 793611076929 + (1 : Int) * 41022605747732643424627092238823797155907917064028722142868096955919526332039074430856593714830096836968944794468732932747263735076321052550512613785600000000000) * (3729327795248422129511553839893072468718901551275338376624372450538138757458097675532417610439099712451722254042612084795205794097847368413682964889600000000000 : Int) = (-1215864803732197477067239341172650469931271029082857501400397888165618420504443803780411334302712191241868242840367990807787840620679351219998230783711246673951 : Int) * 41022605747732643424627092238823797155907917064028722142868096955919526332039074430856593714830096836968944794468732932747263735076321052550512613785600000000000 * 793611076929 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G036082F02LogY * q11EdgeS003G036082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G036082F02LogY) * q11EdgeS003G036082F02LogP6) / ((1 : Rat) - (q11EdgeS003G036082F02LogY ^ 2))))) + ((q11EdgeS003G036082F02LogUp - q11EdgeS003G036082F02LogDown) / q11EdgeS003G036082F02LogDown)) = N3.frac (-1215864803732197477067239341172650469931271029082857501400397888165618420504443803780411334302712191241868242840367990807787840620679351219998230783711246673951) (3729327795248422129511553839893072468718901551275338376624372450538138757458097675532417610439099712451722254042612084795205794097847368413682964889600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G036082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3729327795248422129511553839893072468718901551275338376624372450538138757458097675532417610439099712451722254042612084795205794097847368413682964889600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (7283843350094574471702253593541157165466604592334645266844477442457302260660347022524253145388866625882270027426976728115636316597358141432974540800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1215864803732197477067239341172650469931271029082857501400397888165618420504443803780411334302712191241868242840367990807787840620679351219998230783711246673951 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 3729327795248422129511553839893072468718901551275338376624372450538138757458097675532417610439099712451722254042612084795205794097847368413682964889600000000000) * (7283843350094574471702253593541157165466604592334645266844477442457302260660347022524253145388866625882270027426976728115636316597358141432974540800000000000000000000 : Int) = (22869141464002356536509823562413574934831866334756417521648746538463483674380357601156841372005119491633421809559970831787568659687941784975305832467380367121801779397 : Int) * 3729327795248422129511553839893072468718901551275338376624372450538138757458097675532417610439099712451722254042612084795205794097847368413682964889600000000000 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G036082F02LogY * q11EdgeS003G036082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G036082F02LogY) * q11EdgeS003G036082F02LogP6) / ((1 : Rat) - (q11EdgeS003G036082F02LogY ^ 2))))) + ((q11EdgeS003G036082F02LogUp - q11EdgeS003G036082F02LogDown) / q11EdgeS003G036082F02LogDown)) + ((q11EdgeS003G036082F02LogK : Rat) * L2.hi)) = N3.frac (22869141464002356536509823562413574934831866334756417521648746538463483674380357601156841372005119491633421809559970831787568659687941784975305832467380367121801779397) (7283843350094574471702253593541157165466604592334645266844477442457302260660347022524253145388866625882270027426976728115636316597358141432974540800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (80122276851040319188724789528952728820132650515681097935289251867030324867263817247766784599277532884704970301696744009271999482570939555762719948800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3452145487849 : Int) * 80122276851040319188724789528952728820132650515681097935289251867030324867263817247766784599277532884704970301696744009271999482570939555762719948800000000000000000000 ≤ (251560556087077958085090255429333135054939795533288539192676239379794497631814281705740118271655054458556226921381931133245283762971981268661720738224139302794338004873 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31608704618872214355332119593470789137350465697563838800445857746891439824688157443169956090103420563517219365699466604813974707243949048619486220780325094252450152448 rfl
  have hInt115 : (251560556087077958085090255429333135054939795533288539192676239379794497631814281705740118271655054458556226921381931133245283762971981268661720738224139302794338004873 : Int) * 1099511627776 < ((3452145487849 : Int)+1) * 80122276851040319188724789528952728820132650515681097935289251867030324867263817247766784599277532884704970301696744009271999482570939555762719948800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48513572232168104833392669935481939682782184818117259134843394120138885042575659804596828509174112321187750935997277404458024775326990507143233728019674905747549847551 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G036082F02LogY * q11EdgeS003G036082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G036082F02LogY) * q11EdgeS003G036082F02LogP6) / ((1 : Rat) - (q11EdgeS003G036082F02LogY ^ 2))))) + ((q11EdgeS003G036082F02LogK : Rat) * L2.lo))) = N3.frac (3452145487849) 1099511627776 := root129_rdn_cert (3452145487849 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (7283843350094574471702253593541157165466604592334645266844477442457302260660347022524253145388866625882270027426976728115636316597358141432974540800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3452145488082 : Int)-1) * 7283843350094574471702253593541157165466604592334645266844477442457302260660347022524253145388866625882270027426976728115636316597358141432974540800000000000000000000 < (22869141464002356536509823562413574934831866334756417521648746538463483674380357601156841372005119491633421809559970831787568659687941784975305832467380367121801779397 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7065796233250724341134715775096286093163537693475958504872024123690176774110262363521656501488535837965173882848533286975501885030570921973289671836746522808729731071 rfl
  have hInt119 : (22869141464002356536509823562413574934831866334756417521648746538463483674380357601156841372005119491633421809559970831787568659687941784975305832467380367121801779397 : Int) * 1099511627776 ≤ (3452145488082 : Int) * 7283843350094574471702253593541157165466604592334645266844477442457302260660347022524253145388866625882270027426976728115636316597358141432974540800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 218047116843850130567537818444871072303066898858686761972453318767125486550084659002596643900330787917096144578443441140134431566787219459684868963253477191270268928 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G036082F02LogY * q11EdgeS003G036082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G036082F02LogY) * q11EdgeS003G036082F02LogP6) / ((1 : Rat) - (q11EdgeS003G036082F02LogY ^ 2))))) + ((q11EdgeS003G036082F02LogUp - q11EdgeS003G036082F02LogDown) / q11EdgeS003G036082F02LogDown)) + ((q11EdgeS003G036082F02LogK : Rat) * L2.hi))) = N3.frac (3452145488082) 1099511627776 := root129_rup_cert (3452145488082 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G036082F02LogPositive.lo = N3.frac (3452145487849) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G036082F02LogPositive.hi = N3.frac (1726072744041) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3452145487849 : Int) * 1099511627776 = (3452145487849 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G036082F02LogY * q11EdgeS003G036082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G036082F02LogY) * q11EdgeS003G036082F02LogP6) / ((1 : Rat) - (q11EdgeS003G036082F02LogY ^ 2))))) + ((q11EdgeS003G036082F02LogK : Rat) * L2.lo))) = q11EdgeS003G036082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3452145488082 : Int) * 549755813888 = (1726072744041 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G036082F02LogY * q11EdgeS003G036082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G036082F02LogY) * q11EdgeS003G036082F02LogP6) / ((1 : Rat) - (q11EdgeS003G036082F02LogY ^ 2))))) + ((q11EdgeS003G036082F02LogUp - q11EdgeS003G036082F02LogDown) / q11EdgeS003G036082F02LogDown)) + ((q11EdgeS003G036082F02LogK : Rat) * L2.hi))) = q11EdgeS003G036082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G036082F02LogValue : QI := ⟨((3452145487849 : Rat) / 1099511627776), ((1726072744041 : Rat) / 549755813888)⟩
theorem q11EdgeS003G036082F02LogValue_exact : logI q11EdgeS003G036082F02LogArgument = q11EdgeS003G036082F02LogValue := by
  refine q11LogI082_exact q11EdgeS003G036082F02LogArgument q11EdgeS003G036082F02LogK q11EdgeS003G036082F02LogPositive q11EdgeS003G036082F02LogValue q11EdgeS003G036082F02LogK_exact q11EdgeS003G036082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082F02LogArgument = N3.frac (155981938498620269664936542921995215770201) (6753306188322459053755329023280025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6753306188322459053755329023280025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6753306188322459053755329023280024999999 rfl
  have hInt7 : (0 : Int) * 6753306188322459053755329023280025000000 < (155981938498620269664936542921995215770201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 155981938498620269664936542921995215770200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G036082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G036082F02LogPositive.lo = N3.frac (3452145487849) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G036082F02LogPositive.hi = N3.frac (1726072744041) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G036082F02LogValue.lo = N3.frac (3452145487849) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G036082F02LogValue.hi = N3.frac (1726072744041) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3452145487849 : Int) * 1099511627776 = (3452145487849 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G036082F02LogPositive.lo = q11EdgeS003G036082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1726072744041 : Int) * 549755813888 = (1726072744041 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G036082F02LogPositive.hi = q11EdgeS003G036082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G036082F02AtanMagnitude : Rat := ((392837418961834026149 : Rat) / 40751696431250000000)
def q11EdgeS003G036082F02AtanReduced : Rat := ((40751696431250000000 : Rat) / 392837418961834026149)
def q11EdgeS003G036082F02AtanRatio : Rat := ((40751696431250000000 : Rat) / 392837418961834026149)
def q11EdgeS003G036082F02AtanDown : Rat := ((57029908449 : Rat) / 549755813888)
def q11EdgeS003G036082F02AtanUp : Rat := ((114059816899 : Rat) / 1099511627776)
def q11EdgeS003G036082F02AtanIndex : Nat := 0
theorem q11EdgeS003G036082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G036082F02AtanArgument = q11EdgeS003G036082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G036082F02AtanArgument = N3.frac (392837418961834026149) (40751696431250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (40751696431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40751696431249999999 rfl
  have hInt5 : (0 : Int) * 40751696431250000000 ≤ (392837418961834026149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 392837418961834026149 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G036082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G036082F02AtanMagnitude = N3.frac (392837418961834026149) (40751696431250000000) := rfl
  have hInt8 : (40751696431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (40751696431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (392837418961834026149 : Int) * 40751696431250000000 = (392837418961834026149 : Int) * 40751696431250000000 := rfl
  have hBridge11 : q11EdgeS003G036082F02AtanArgument = q11EdgeS003G036082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G036082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G036082F02AtanMagnitude = q11EdgeS003G036082F02AtanReduced := by
  have hBridge1 : q11EdgeS003G036082F02AtanMagnitude = N3.frac (392837418961834026149) (40751696431250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (40751696431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40751696431249999999 rfl
  have hInt5 : (1 : Int) * 40751696431250000000 < (392837418961834026149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 352085722530584026148 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G036082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (40751696431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (392837418961834026149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (392837418961834026149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 40751696431250000000 * (392837418961834026149 : Int) = (40751696431250000000 : Int) * 1 * (392837418961834026149 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G036082F02AtanMagnitude) = N3.frac (40751696431250000000) (392837418961834026149) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G036082F02AtanReduced = N3.frac (40751696431250000000) (392837418961834026149) := rfl
  have hInt14 : (392837418961834026149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (392837418961834026149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (40751696431250000000 : Int) * 392837418961834026149 = (40751696431250000000 : Int) * 392837418961834026149 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G036082F02AtanMagnitude) = q11EdgeS003G036082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G036082F02AtanIndex_exact : atIdx q11EdgeS003G036082F02AtanReduced = q11EdgeS003G036082F02AtanIndex := by
  have hBridge1 : q11EdgeS003G036082F02AtanReduced = N3.frac (40751696431250000000) (392837418961834026149) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (392837418961834026149 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 392837418961834026148 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (40751696431250000000 : Int) * 8 < (1 : Int) * 392837418961834026149 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66823847511834026148 rfl
  have hBridge13 : q11EdgeS003G036082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G036082F02AtanIndex]
theorem q11EdgeS003G036082F02AtanRatio_exact : (q11EdgeS003G036082F02AtanReduced - (q11EdgeS003G036082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G036082F02AtanReduced * ((q11EdgeS003G036082F02AtanIndex : Rat) / 4)) = q11EdgeS003G036082F02AtanRatio := by
  have hBridge1 : q11EdgeS003G036082F02AtanReduced = N3.frac (40751696431250000000) (392837418961834026149) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G036082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G036082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G036082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G036082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (392837418961834026149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (392837418961834026149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((40751696431250000000 : Int) * 1 - (0 : Int) * 392837418961834026149) * (392837418961834026149 : Int) = (40751696431250000000 : Int) * 392837418961834026149 * 1 := rfl
  have hBridge16 : (q11EdgeS003G036082F02AtanReduced - ((q11EdgeS003G036082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (40751696431250000000) (392837418961834026149) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (392837418961834026149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40751696431250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 392837418961834026149 * 1 := rfl
  have hBridge22 : (q11EdgeS003G036082F02AtanReduced * ((q11EdgeS003G036082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G036082F02AtanReduced * ((q11EdgeS003G036082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (392837418961834026149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (392837418961834026149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (40751696431250000000 : Int) * 1 * (392837418961834026149 : Int) = (40751696431250000000 : Int) * 392837418961834026149 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G036082F02AtanReduced - ((q11EdgeS003G036082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G036082F02AtanReduced * ((q11EdgeS003G036082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (40751696431250000000) (392837418961834026149) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G036082F02AtanRatio = N3.frac (40751696431250000000) (392837418961834026149) := rfl
  have hInt35 : (392837418961834026149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (392837418961834026149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (40751696431250000000 : Int) * 392837418961834026149 = (40751696431250000000 : Int) * 392837418961834026149 := rfl
  have hBridge38 : ((q11EdgeS003G036082F02AtanReduced - ((q11EdgeS003G036082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G036082F02AtanReduced * ((q11EdgeS003G036082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G036082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G036082F02AtanDown_exact : rdn q11EdgeS003G036082F02AtanRatio = q11EdgeS003G036082F02AtanDown := by
  have hBridge1 : q11EdgeS003G036082F02AtanRatio = N3.frac (40751696431250000000) (392837418961834026149) := rfl
  have hInt2 : 0 < (392837418961834026149 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (114059816898 : Int) * 392837418961834026149 ≤ (40751696431250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 287395301578915934198 rfl
  have hInt4 : (40751696431250000000 : Int) * 1099511627776 < ((114059816898 : Int)+1) * 392837418961834026149 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 105442117382918091950 rfl
  have hBridge5 : (rdn q11EdgeS003G036082F02AtanRatio) = N3.frac (114059816898) 1099511627776 := root129_rdn_cert (114059816898 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G036082F02AtanDown = N3.frac (57029908449) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (114059816898 : Int) * 549755813888 = (57029908449 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G036082F02AtanRatio) = q11EdgeS003G036082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G036082F02AtanUp_exact : rup q11EdgeS003G036082F02AtanRatio = q11EdgeS003G036082F02AtanUp := by
  have hBridge1 : q11EdgeS003G036082F02AtanRatio = N3.frac (40751696431250000000) (392837418961834026149) := rfl
  have hInt2 : 0 < (392837418961834026149 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((114059816899 : Int)-1) * 392837418961834026149 < (40751696431250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 287395301578915934197 rfl
  have hInt4 : (40751696431250000000 : Int) * 1099511627776 ≤ (114059816899 : Int) * 392837418961834026149 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 105442117382918091951 rfl
  have hBridge5 : (rup q11EdgeS003G036082F02AtanRatio) = N3.frac (114059816899) 1099511627776 := root129_rup_cert (114059816899 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G036082F02AtanUp = N3.frac (114059816899) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (114059816899 : Int) * 1099511627776 = (114059816899 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G036082F02AtanRatio) = q11EdgeS003G036082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G036082F02AtanH0 : Rat := ((967405148694038167075687469842483460244692790777754317413537335457137678581664009018806408374464529119677746874813202333 : Rat) / (385 * 2 ^ 390))
def q11EdgeS003G036082F02AtanH1 : Rat := ((3191741045717270381286935082871603430633935907700656586204613966817323510484379682781057953974121 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS003G036082F02AtanH2 : Rat := ((2109533610107769673180058249066248792160741540433875658942901724564534813 : Rat) / (385 * 2 ^ 234))
def q11EdgeS003G036082F02AtanH3 : Rat := ((996446476511241043244474518631301141444909352071 : Rat) / (77 * 2 ^ 156))
def q11EdgeS003G036082F02AtanH4 : Rat := ((3295274309820918336171575 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G036082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G036082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G036082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G036082F02AtanP1 : Rat := ((3252410457701321585601 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G036082F02AtanP2 : Rat := ((10578173785364920166948878025743900770531201 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G036082F02AtanP3 : Rat := ((34404563042902841523869774735234346841368694563112604540362836801 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G036082F02AtanP4 : Rat := ((111897760633381604112406056662419369519185704478610760367627368767912964566131714502401 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G036082F02AtanP5 : Rat := ((363937446877369587399228006765604754237190449591155417107703923910880007955393522368031587045093516041528001 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G036082F02AtanP6 : Rat := ((1183673958173076030014641148170641386118133958342095582663976116699273911255992905894377415398840255016080351668275003624159913601 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G036082F02AtanH6_exact : hsum (-q11EdgeS003G036082F02AtanDown ^ 2) 6 0 = q11EdgeS003G036082F02AtanH6 := by
  have hBridge1 : q11EdgeS003G036082F02AtanDown = N3.frac (57029908449) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57029908449 : Int) * (57029908449 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3252410457701321585601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G036082F02AtanDown * q11EdgeS003G036082F02AtanDown) = N3.frac (3252410457701321585601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082F02AtanDown ^ 2) = (q11EdgeS003G036082F02AtanDown * q11EdgeS003G036082F02AtanDown) := pow_two q11EdgeS003G036082F02AtanDown
  have hBridge8 : (q11EdgeS003G036082F02AtanDown ^ 2) = N3.frac (3252410457701321585601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082F02AtanDown ^ 2)) = N3.frac (-3252410457701321585601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3252410457701321585601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G036082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G036082F02AtanH5_exact : hsum (-q11EdgeS003G036082F02AtanDown ^ 2) 5 1 = q11EdgeS003G036082F02AtanH5 := by
  have hBridge1 : q11EdgeS003G036082F02AtanDown = N3.frac (57029908449) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57029908449 : Int) * (57029908449 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3252410457701321585601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G036082F02AtanDown * q11EdgeS003G036082F02AtanDown) = N3.frac (3252410457701321585601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082F02AtanDown ^ 2) = (q11EdgeS003G036082F02AtanDown * q11EdgeS003G036082F02AtanDown) := pow_two q11EdgeS003G036082F02AtanDown
  have hBridge8 : (q11EdgeS003G036082F02AtanDown ^ 2) = N3.frac (3252410457701321585601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082F02AtanDown ^ 2)) = N3.frac (-3252410457701321585601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3252410457701321585601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3252410457701321585601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G036082F02AtanDown ^ 2)) * q11EdgeS003G036082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G036082F02AtanDown ^ 2)) * q11EdgeS003G036082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G036082F02AtanDown ^ 2)) * q11EdgeS003G036082F02AtanH6)) = q11EdgeS003G036082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082F02AtanDown ^ 2) 5 0 q11EdgeS003G036082F02AtanH6 q11EdgeS003G036082F02AtanH5 q11EdgeS003G036082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a2a1c2a151bc2cca : q11EdgeS003G036082F02AtanH4 = N3.frac (3295274309820918336171575) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G036082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082F02AtanH4_exact : hsum (-q11EdgeS003G036082F02AtanDown ^ 2) 4 2 = q11EdgeS003G036082F02AtanH4 := by
  have hBridge1 : q11EdgeS003G036082F02AtanDown = N3.frac (57029908449) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57029908449 : Int) * (57029908449 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3252410457701321585601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G036082F02AtanDown * q11EdgeS003G036082F02AtanDown) = N3.frac (3252410457701321585601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082F02AtanDown ^ 2) = (q11EdgeS003G036082F02AtanDown * q11EdgeS003G036082F02AtanDown) := pow_two q11EdgeS003G036082F02AtanDown
  have hBridge8 : (q11EdgeS003G036082F02AtanDown ^ 2) = N3.frac (3252410457701321585601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082F02AtanDown ^ 2)) = N3.frac (-3252410457701321585601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3252410457701321585601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082F02AtanH4 = N3.frac (3295274309820918336171575) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a2a1c2a151bc2cca
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3252410457701321585601 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-3252410457701321585601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G036082F02AtanDown ^ 2)) * q11EdgeS003G036082F02AtanH5) = N3.frac (-3252410457701321585601) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-3252410457701321585601 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3295274309820918336171575 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G036082F02AtanDown ^ 2)) * q11EdgeS003G036082F02AtanH5)) = N3.frac (3295274309820918336171575) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3295274309820918336171575 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3295274309820918336171575 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G036082F02AtanDown ^ 2)) * q11EdgeS003G036082F02AtanH5)) = q11EdgeS003G036082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082F02AtanDown ^ 2) 4 1 q11EdgeS003G036082F02AtanH5 q11EdgeS003G036082F02AtanH4 q11EdgeS003G036082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f11155a8adedd04d : q11EdgeS003G036082F02AtanH3 = N3.frac (996446476511241043244474518631301141444909352071) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G036082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082F02AtanH3_exact : hsum (-q11EdgeS003G036082F02AtanDown ^ 2) 3 3 = q11EdgeS003G036082F02AtanH3 := by
  have hBridge1 : q11EdgeS003G036082F02AtanDown = N3.frac (57029908449) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57029908449 : Int) * (57029908449 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3252410457701321585601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G036082F02AtanDown * q11EdgeS003G036082F02AtanDown) = N3.frac (3252410457701321585601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082F02AtanDown ^ 2) = (q11EdgeS003G036082F02AtanDown * q11EdgeS003G036082F02AtanDown) := pow_two q11EdgeS003G036082F02AtanDown
  have hBridge8 : (q11EdgeS003G036082F02AtanDown ^ 2) = N3.frac (3252410457701321585601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082F02AtanDown ^ 2)) = N3.frac (-3252410457701321585601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3252410457701321585601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082F02AtanH3 = N3.frac (996446476511241043244474518631301141444909352071) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f11155a8adedd04d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082F02AtanH4 = N3.frac (3295274309820918336171575) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a2a1c2a151bc2cca
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3252410457701321585601 : Int) * (3295274309820918336171575 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-1190842736250673288651257694449062081220610175 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G036082F02AtanDown ^ 2)) * q11EdgeS003G036082F02AtanH4) = N3.frac (-1190842736250673288651257694449062081220610175) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-1190842736250673288651257694449062081220610175 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (996446476511241043244474518631301141444909352071 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G036082F02AtanDown ^ 2)) * q11EdgeS003G036082F02AtanH4)) = N3.frac (996446476511241043244474518631301141444909352071) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (996446476511241043244474518631301141444909352071 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (996446476511241043244474518631301141444909352071 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G036082F02AtanDown ^ 2)) * q11EdgeS003G036082F02AtanH4)) = q11EdgeS003G036082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082F02AtanDown ^ 2) 3 2 q11EdgeS003G036082F02AtanH4 q11EdgeS003G036082F02AtanH3 q11EdgeS003G036082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c6e0254f31309f0a : q11EdgeS003G036082F02AtanH2 = N3.frac (2109533610107769673180058249066248792160741540433875658942901724564534813) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G036082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082F02AtanH2_exact : hsum (-q11EdgeS003G036082F02AtanDown ^ 2) 2 4 = q11EdgeS003G036082F02AtanH2 := by
  have hBridge1 : q11EdgeS003G036082F02AtanDown = N3.frac (57029908449) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57029908449 : Int) * (57029908449 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3252410457701321585601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G036082F02AtanDown * q11EdgeS003G036082F02AtanDown) = N3.frac (3252410457701321585601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082F02AtanDown ^ 2) = (q11EdgeS003G036082F02AtanDown * q11EdgeS003G036082F02AtanDown) := pow_two q11EdgeS003G036082F02AtanDown
  have hBridge8 : (q11EdgeS003G036082F02AtanDown ^ 2) = N3.frac (3252410457701321585601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082F02AtanDown ^ 2)) = N3.frac (-3252410457701321585601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3252410457701321585601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082F02AtanH2 = N3.frac (2109533610107769673180058249066248792160741540433875658942901724564534813) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c6e0254f31309f0a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082F02AtanH3 = N3.frac (996446476511241043244474518631301141444909352071) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f11155a8adedd04d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3252410457701321585601 : Int) * (996446476511241043244474518631301141444909352071 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-3240852940744794669969311303015009438840004598920680009431147273129671 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G036082F02AtanDown ^ 2)) * q11EdgeS003G036082F02AtanH3) = N3.frac (-3240852940744794669969311303015009438840004598920680009431147273129671) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-3240852940744794669969311303015009438840004598920680009431147273129671 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2109533610107769673180058249066248792160741540433875658942901724564534813 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G036082F02AtanDown ^ 2)) * q11EdgeS003G036082F02AtanH3)) = N3.frac (2109533610107769673180058249066248792160741540433875658942901724564534813) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2109533610107769673180058249066248792160741540433875658942901724564534813 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2109533610107769673180058249066248792160741540433875658942901724564534813 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G036082F02AtanDown ^ 2)) * q11EdgeS003G036082F02AtanH3)) = q11EdgeS003G036082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082F02AtanDown ^ 2) 2 3 q11EdgeS003G036082F02AtanH3 q11EdgeS003G036082F02AtanH2 q11EdgeS003G036082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9f373164da21c789 : q11EdgeS003G036082F02AtanH1 = N3.frac (3191741045717270381286935082871603430633935907700656586204613966817323510484379682781057953974121) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G036082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082F02AtanH1_exact : hsum (-q11EdgeS003G036082F02AtanDown ^ 2) 1 5 = q11EdgeS003G036082F02AtanH1 := by
  have hBridge1 : q11EdgeS003G036082F02AtanDown = N3.frac (57029908449) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57029908449 : Int) * (57029908449 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3252410457701321585601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G036082F02AtanDown * q11EdgeS003G036082F02AtanDown) = N3.frac (3252410457701321585601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082F02AtanDown ^ 2) = (q11EdgeS003G036082F02AtanDown * q11EdgeS003G036082F02AtanDown) := pow_two q11EdgeS003G036082F02AtanDown
  have hBridge8 : (q11EdgeS003G036082F02AtanDown ^ 2) = N3.frac (3252410457701321585601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082F02AtanDown ^ 2)) = N3.frac (-3252410457701321585601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3252410457701321585601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082F02AtanH1 = N3.frac (3191741045717270381286935082871603430633935907700656586204613966817323510484379682781057953974121) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9f373164da21c789
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082F02AtanH2 = N3.frac (2109533610107769673180058249066248792160741540433875658942901724564534813) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c6e0254f31309f0a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3252410457701321585601 : Int) * (2109533610107769673180058249066248792160741540433875658942901724564534813 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-6861069174386932438317676640816518072595896791592747866184692065520541330137256467304124027613 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G036082F02AtanDown ^ 2)) * q11EdgeS003G036082F02AtanH2) = N3.frac (-6861069174386932438317676640816518072595896791592747866184692065520541330137256467304124027613) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-6861069174386932438317676640816518072595896791592747866184692065520541330137256467304124027613 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3191741045717270381286935082871603430633935907700656586204613966817323510484379682781057953974121 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G036082F02AtanDown ^ 2)) * q11EdgeS003G036082F02AtanH2)) = N3.frac (3191741045717270381286935082871603430633935907700656586204613966817323510484379682781057953974121) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3191741045717270381286935082871603430633935907700656586204613966817323510484379682781057953974121 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3191741045717270381286935082871603430633935907700656586204613966817323510484379682781057953974121 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G036082F02AtanDown ^ 2)) * q11EdgeS003G036082F02AtanH2)) = q11EdgeS003G036082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082F02AtanDown ^ 2) 1 4 q11EdgeS003G036082F02AtanH2 q11EdgeS003G036082F02AtanH1 q11EdgeS003G036082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_bdb3561d982d9b33 : q11EdgeS003G036082F02AtanH0 = N3.frac (967405148694038167075687469842483460244692790777754317413537335457137678581664009018806408374464529119677746874813202333) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G036082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082F02AtanH0_exact : hsum (-q11EdgeS003G036082F02AtanDown ^ 2) 0 6 = q11EdgeS003G036082F02AtanH0 := by
  have hBridge1 : q11EdgeS003G036082F02AtanDown = N3.frac (57029908449) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57029908449 : Int) * (57029908449 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3252410457701321585601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G036082F02AtanDown * q11EdgeS003G036082F02AtanDown) = N3.frac (3252410457701321585601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082F02AtanDown ^ 2) = (q11EdgeS003G036082F02AtanDown * q11EdgeS003G036082F02AtanDown) := pow_two q11EdgeS003G036082F02AtanDown
  have hBridge8 : (q11EdgeS003G036082F02AtanDown ^ 2) = N3.frac (3252410457701321585601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082F02AtanDown ^ 2)) = N3.frac (-3252410457701321585601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3252410457701321585601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082F02AtanH0 = N3.frac (967405148694038167075687469842483460244692790777754317413537335457137678581664009018806408374464529119677746874813202333) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_bdb3561d982d9b33
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082F02AtanH1 = N3.frac (3191741045717270381286935082871603430633935907700656586204613966817323510484379682781057953974121) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9f373164da21c789
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3252410457701321585601 : Int) * (3191741045717270381286935082871603430633935907700656586204613966817323510484379682781057953974121 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-3460283985121800714868078225055183912471984846514288484708614023476905868027260446441112145899792269797566806346743907 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G036082F02AtanDown ^ 2)) * q11EdgeS003G036082F02AtanH1) = N3.frac (-3460283985121800714868078225055183912471984846514288484708614023476905868027260446441112145899792269797566806346743907) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-3460283985121800714868078225055183912471984846514288484708614023476905868027260446441112145899792269797566806346743907 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (967405148694038167075687469842483460244692790777754317413537335457137678581664009018806408374464529119677746874813202333 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G036082F02AtanDown ^ 2)) * q11EdgeS003G036082F02AtanH1)) = N3.frac (967405148694038167075687469842483460244692790777754317413537335457137678581664009018806408374464529119677746874813202333) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (967405148694038167075687469842483460244692790777754317413537335457137678581664009018806408374464529119677746874813202333 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (967405148694038167075687469842483460244692790777754317413537335457137678581664009018806408374464529119677746874813202333 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G036082F02AtanDown ^ 2)) * q11EdgeS003G036082F02AtanH1)) = q11EdgeS003G036082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082F02AtanDown ^ 2) 0 5 q11EdgeS003G036082F02AtanH1 q11EdgeS003G036082F02AtanH0 q11EdgeS003G036082F02AtanH1_exact hBridge33
theorem q11EdgeS003G036082F02AtanP0_exact : (q11EdgeS003G036082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G036082F02AtanP0 := by
  have hBridge1 : q11EdgeS003G036082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G036082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3e14939c321bdbca : q11EdgeS003G036082F02AtanP1 = N3.frac (3252410457701321585601) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G036082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082F02AtanP1_exact : (q11EdgeS003G036082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G036082F02AtanP1 := by
  have hBridge1 : q11EdgeS003G036082F02AtanP1 = N3.frac (3252410457701321585601) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3e14939c321bdbca
  have hBridge2 : q11EdgeS003G036082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G036082F02AtanDown = N3.frac (57029908449) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57029908449 : Int) * (57029908449 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3252410457701321585601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G036082F02AtanDown * q11EdgeS003G036082F02AtanDown) = N3.frac (3252410457701321585601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082F02AtanDown ^ 2) = (q11EdgeS003G036082F02AtanDown * q11EdgeS003G036082F02AtanDown) := pow_two q11EdgeS003G036082F02AtanDown
  have hBridge10 : (q11EdgeS003G036082F02AtanDown ^ 2) = N3.frac (3252410457701321585601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3252410457701321585601 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3252410457701321585601 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082F02AtanP0 * (q11EdgeS003G036082F02AtanDown ^ 2)) = N3.frac (3252410457701321585601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3252410457701321585601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (3252410457701321585601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082F02AtanP0 * (q11EdgeS003G036082F02AtanDown ^ 2)) = q11EdgeS003G036082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082F02AtanDown ^ 2) 0 q11EdgeS003G036082F02AtanP0 q11EdgeS003G036082F02AtanP1 q11EdgeS003G036082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0c1213168fc382ec : q11EdgeS003G036082F02AtanP2 = N3.frac (10578173785364920166948878025743900770531201) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G036082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082F02AtanP2_exact : (q11EdgeS003G036082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G036082F02AtanP2 := by
  have hBridge1 : q11EdgeS003G036082F02AtanP2 = N3.frac (10578173785364920166948878025743900770531201) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0c1213168fc382ec
  have hBridge2 : q11EdgeS003G036082F02AtanP1 = N3.frac (3252410457701321585601) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3e14939c321bdbca
  have hBridge3 : q11EdgeS003G036082F02AtanDown = N3.frac (57029908449) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57029908449 : Int) * (57029908449 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3252410457701321585601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G036082F02AtanDown * q11EdgeS003G036082F02AtanDown) = N3.frac (3252410457701321585601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082F02AtanDown ^ 2) = (q11EdgeS003G036082F02AtanDown * q11EdgeS003G036082F02AtanDown) := pow_two q11EdgeS003G036082F02AtanDown
  have hBridge10 : (q11EdgeS003G036082F02AtanDown ^ 2) = N3.frac (3252410457701321585601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3252410457701321585601 : Int) * (3252410457701321585601 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (10578173785364920166948878025743900770531201 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082F02AtanP1 * (q11EdgeS003G036082F02AtanDown ^ 2)) = N3.frac (10578173785364920166948878025743900770531201) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10578173785364920166948878025743900770531201 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (10578173785364920166948878025743900770531201 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082F02AtanP1 * (q11EdgeS003G036082F02AtanDown ^ 2)) = q11EdgeS003G036082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082F02AtanDown ^ 2) 1 q11EdgeS003G036082F02AtanP1 q11EdgeS003G036082F02AtanP2 q11EdgeS003G036082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a274ff7590aeef1b : q11EdgeS003G036082F02AtanP3 = N3.frac (34404563042902841523869774735234346841368694563112604540362836801) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G036082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082F02AtanP3_exact : (q11EdgeS003G036082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G036082F02AtanP3 := by
  have hBridge1 : q11EdgeS003G036082F02AtanP3 = N3.frac (34404563042902841523869774735234346841368694563112604540362836801) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a274ff7590aeef1b
  have hBridge2 : q11EdgeS003G036082F02AtanP2 = N3.frac (10578173785364920166948878025743900770531201) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0c1213168fc382ec
  have hBridge3 : q11EdgeS003G036082F02AtanDown = N3.frac (57029908449) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57029908449 : Int) * (57029908449 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3252410457701321585601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G036082F02AtanDown * q11EdgeS003G036082F02AtanDown) = N3.frac (3252410457701321585601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082F02AtanDown ^ 2) = (q11EdgeS003G036082F02AtanDown * q11EdgeS003G036082F02AtanDown) := pow_two q11EdgeS003G036082F02AtanDown
  have hBridge10 : (q11EdgeS003G036082F02AtanDown ^ 2) = N3.frac (3252410457701321585601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10578173785364920166948878025743900770531201 : Int) * (3252410457701321585601 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (34404563042902841523869774735234346841368694563112604540362836801 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082F02AtanP2 * (q11EdgeS003G036082F02AtanDown ^ 2)) = N3.frac (34404563042902841523869774735234346841368694563112604540362836801) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34404563042902841523869774735234346841368694563112604540362836801 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (34404563042902841523869774735234346841368694563112604540362836801 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082F02AtanP2 * (q11EdgeS003G036082F02AtanDown ^ 2)) = q11EdgeS003G036082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082F02AtanDown ^ 2) 2 q11EdgeS003G036082F02AtanP2 q11EdgeS003G036082F02AtanP3 q11EdgeS003G036082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_144ee7f60edc7b3a : q11EdgeS003G036082F02AtanP4 = N3.frac (111897760633381604112406056662419369519185704478610760367627368767912964566131714502401) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G036082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082F02AtanP4_exact : (q11EdgeS003G036082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G036082F02AtanP4 := by
  have hBridge1 : q11EdgeS003G036082F02AtanP4 = N3.frac (111897760633381604112406056662419369519185704478610760367627368767912964566131714502401) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_144ee7f60edc7b3a
  have hBridge2 : q11EdgeS003G036082F02AtanP3 = N3.frac (34404563042902841523869774735234346841368694563112604540362836801) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a274ff7590aeef1b
  have hBridge3 : q11EdgeS003G036082F02AtanDown = N3.frac (57029908449) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57029908449 : Int) * (57029908449 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3252410457701321585601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G036082F02AtanDown * q11EdgeS003G036082F02AtanDown) = N3.frac (3252410457701321585601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082F02AtanDown ^ 2) = (q11EdgeS003G036082F02AtanDown * q11EdgeS003G036082F02AtanDown) := pow_two q11EdgeS003G036082F02AtanDown
  have hBridge10 : (q11EdgeS003G036082F02AtanDown ^ 2) = N3.frac (3252410457701321585601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (34404563042902841523869774735234346841368694563112604540362836801 : Int) * (3252410457701321585601 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (111897760633381604112406056662419369519185704478610760367627368767912964566131714502401 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082F02AtanP3 * (q11EdgeS003G036082F02AtanDown ^ 2)) = N3.frac (111897760633381604112406056662419369519185704478610760367627368767912964566131714502401) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (111897760633381604112406056662419369519185704478610760367627368767912964566131714502401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (111897760633381604112406056662419369519185704478610760367627368767912964566131714502401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082F02AtanP3 * (q11EdgeS003G036082F02AtanDown ^ 2)) = q11EdgeS003G036082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082F02AtanDown ^ 2) 3 q11EdgeS003G036082F02AtanP3 q11EdgeS003G036082F02AtanP4 q11EdgeS003G036082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b7bbb29c96982852 : q11EdgeS003G036082F02AtanP5 = N3.frac (363937446877369587399228006765604754237190449591155417107703923910880007955393522368031587045093516041528001) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G036082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082F02AtanP5_exact : (q11EdgeS003G036082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G036082F02AtanP5 := by
  have hBridge1 : q11EdgeS003G036082F02AtanP5 = N3.frac (363937446877369587399228006765604754237190449591155417107703923910880007955393522368031587045093516041528001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b7bbb29c96982852
  have hBridge2 : q11EdgeS003G036082F02AtanP4 = N3.frac (111897760633381604112406056662419369519185704478610760367627368767912964566131714502401) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_144ee7f60edc7b3a
  have hBridge3 : q11EdgeS003G036082F02AtanDown = N3.frac (57029908449) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57029908449 : Int) * (57029908449 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3252410457701321585601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G036082F02AtanDown * q11EdgeS003G036082F02AtanDown) = N3.frac (3252410457701321585601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082F02AtanDown ^ 2) = (q11EdgeS003G036082F02AtanDown * q11EdgeS003G036082F02AtanDown) := pow_two q11EdgeS003G036082F02AtanDown
  have hBridge10 : (q11EdgeS003G036082F02AtanDown ^ 2) = N3.frac (3252410457701321585601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (111897760633381604112406056662419369519185704478610760367627368767912964566131714502401 : Int) * (3252410457701321585601 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (363937446877369587399228006765604754237190449591155417107703923910880007955393522368031587045093516041528001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082F02AtanP4 * (q11EdgeS003G036082F02AtanDown ^ 2)) = N3.frac (363937446877369587399228006765604754237190449591155417107703923910880007955393522368031587045093516041528001) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (363937446877369587399228006765604754237190449591155417107703923910880007955393522368031587045093516041528001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (363937446877369587399228006765604754237190449591155417107703923910880007955393522368031587045093516041528001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082F02AtanP4 * (q11EdgeS003G036082F02AtanDown ^ 2)) = q11EdgeS003G036082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082F02AtanDown ^ 2) 4 q11EdgeS003G036082F02AtanP4 q11EdgeS003G036082F02AtanP5 q11EdgeS003G036082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_11fd9c65d40659d3 : q11EdgeS003G036082F02AtanP6 = N3.frac (1183673958173076030014641148170641386118133958342095582663976116699273911255992905894377415398840255016080351668275003624159913601) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G036082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082F02AtanP6_exact : (q11EdgeS003G036082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G036082F02AtanP6 := by
  have hBridge1 : q11EdgeS003G036082F02AtanP6 = N3.frac (1183673958173076030014641148170641386118133958342095582663976116699273911255992905894377415398840255016080351668275003624159913601) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_11fd9c65d40659d3
  have hBridge2 : q11EdgeS003G036082F02AtanP5 = N3.frac (363937446877369587399228006765604754237190449591155417107703923910880007955393522368031587045093516041528001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b7bbb29c96982852
  have hBridge3 : q11EdgeS003G036082F02AtanDown = N3.frac (57029908449) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57029908449 : Int) * (57029908449 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3252410457701321585601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G036082F02AtanDown * q11EdgeS003G036082F02AtanDown) = N3.frac (3252410457701321585601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082F02AtanDown ^ 2) = (q11EdgeS003G036082F02AtanDown * q11EdgeS003G036082F02AtanDown) := pow_two q11EdgeS003G036082F02AtanDown
  have hBridge10 : (q11EdgeS003G036082F02AtanDown ^ 2) = N3.frac (3252410457701321585601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (363937446877369587399228006765604754237190449591155417107703923910880007955393522368031587045093516041528001 : Int) * (3252410457701321585601 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1183673958173076030014641148170641386118133958342095582663976116699273911255992905894377415398840255016080351668275003624159913601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082F02AtanP5 * (q11EdgeS003G036082F02AtanDown ^ 2)) = N3.frac (1183673958173076030014641148170641386118133958342095582663976116699273911255992905894377415398840255016080351668275003624159913601) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1183673958173076030014641148170641386118133958342095582663976116699273911255992905894377415398840255016080351668275003624159913601 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1183673958173076030014641148170641386118133958342095582663976116699273911255992905894377415398840255016080351668275003624159913601 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082F02AtanP5 * (q11EdgeS003G036082F02AtanDown ^ 2)) = q11EdgeS003G036082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082F02AtanDown ^ 2) 5 q11EdgeS003G036082F02AtanP5 q11EdgeS003G036082F02AtanP6 q11EdgeS003G036082F02AtanP5_exact hBridge19
def q11EdgeS003G036082F02AtanSeries : QI := ⟨((216767457111548985630571121427663886435908589919281664663023885500942840436617456147218099491571671984566629634971184725989645174649252537094628790509027359 : Rat) / (5005 * 2 ^ 507)), ((216767457113508233809544433136144775006084985596425754563332693841937737493513866538747768967587833821495018893610637650052236589404139125103482310471925729 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS003G036082F02AtanShifted : QI := ⟨((216767457111548985630571121427663886435908589919281664663023885500942840436617456147218099491571671984566629634971184725989645174649252537094628790509027359 : Rat) / (5005 * 2 ^ 507)), ((216767457113508233809544433136144775006084985596425754563332693841937737493513866538747768967587833821495018893610637650052236589404139125103482310471925729 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS003G036082F02AtanPositive : QI := ⟨((58694734146134825740558836079581381585470642792309727569212102113434495544253017248556954473596287421140652057297507862503524921171018452104274934850014150286061387077219 : Rat) / (95462799072265625 * 2 ^ 507)), ((58694734146172195434113879042679789525537984499806795125682766254953661388036763763865624617728131281216230365753505122029745464867465576727870711143400198813367408568733 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS003G036082F02AtanValue : QI := ⟨((403363883129 : Rat) / 274877906944), ((806727766259 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_ed708a1ee3583b8b : q11EdgeS003G036082F02AtanSeries.lo = N3.frac (216767457111548985630571121427663886435908589919281664663023885500942840436617456147218099491571671984566629634971184725989645174649252537094628790509027359) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G036082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6bd91aad05ec4e0a : q11EdgeS003G036082F02AtanSeries.hi = N3.frac (216767457113508233809544433136144775006084985596425754563332693841937737493513866538747768967587833821495018893610637650052236589404139125103482310471925729) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G036082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082F02AtanSeries_exact : atser q11EdgeS003G036082F02AtanRatio = q11EdgeS003G036082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G036082F02AtanRatio q11EdgeS003G036082F02AtanDown q11EdgeS003G036082F02AtanUp q11EdgeS003G036082F02AtanH0 q11EdgeS003G036082F02AtanP6 q11EdgeS003G036082F02AtanSeries
    q11EdgeS003G036082F02AtanDown_exact q11EdgeS003G036082F02AtanUp_exact q11EdgeS003G036082F02AtanH0_exact q11EdgeS003G036082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082F02AtanDown = N3.frac (57029908449) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G036082F02AtanUp = N3.frac (114059816899) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G036082F02AtanH0 = N3.frac (967405148694038167075687469842483460244692790777754317413537335457137678581664009018806408374464529119677746874813202333) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_bdb3561d982d9b33
  have hBridge7 : q11EdgeS003G036082F02AtanP6 = N3.frac (1183673958173076030014641148170641386118133958342095582663976116699273911255992905894377415398840255016080351668275003624159913601) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_11fd9c65d40659d3
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (57029908449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57029908449 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G036082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (57029908449 : Int) * (967405148694038167075687469842483460244692790777754317413537335457137678581664009018806408374464529119677746874813202333 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (55171027063112228580438222458853280188551560996185640227908520714363963373100686604420839788850219005093116468653192793027503211517 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G036082F02AtanDown * q11EdgeS003G036082F02AtanH0) = N3.frac (55171027063112228580438222458853280188551560996185640227908520714363963373100686604420839788850219005093116468653192793027503211517) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (57029908449 : Int) * (1183673958173076030014641148170641386118133958342095582663976116699273911255992905894377415398840255016080351668275003624159913601 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (67504817468075981288451360809759922079927639142967690902133869465682131223703426025749816464049102564342875478469447874440983077200779914849 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G036082F02AtanDown * q11EdgeS003G036082F02AtanP6) = N3.frac (67504817468075981288451360809759922079927639142967690902133869465682131223703426025749816464049102564342875478469447874440983077200779914849) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (67504817468075981288451360809759922079927639142967690902133869465682131223703426025749816464049102564342875478469447874440983077200779914849 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (67504817468075981288451360809759922079927639142967690902133869465682131223703426025749816464049102564342875478469447874440983077200779914849 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G036082F02AtanDown * q11EdgeS003G036082F02AtanP6) / (13 : Rat)) = N3.frac (67504817468075981288451360809759922079927639142967690902133869465682131223703426025749816464049102564342875478469447874440983077200779914849) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((55171027063112228580438222458853280188551560996185640227908520714363963373100686604420839788850219005093116468653192793027503211517 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (67504817468075981288451360809759922079927639142967690902133869465682131223703426025749816464049102564342875478469447874440983077200779914849 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (216767457111548985630571121427663886435908589919281664663023885500942840436617456147218099491571671984566629634971184725989645174649252537094628790509027359 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G036082F02AtanDown * q11EdgeS003G036082F02AtanH0) - ((q11EdgeS003G036082F02AtanDown * q11EdgeS003G036082F02AtanP6) / (13 : Rat))) = N3.frac (216767457111548985630571121427663886435908589919281664663023885500942840436617456147218099491571671984566629634971184725989645174649252537094628790509027359) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((55171027063112228580438222458853280188551560996185640227908520714363963373100686604420839788850219005093116468653192793027503211517 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (67504817468075981288451360809759922079927639142967690902133869465682131223703426025749816464049102564342875478469447874440983077200779914849 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (216767457111600964340021539933255993983732105059283208945163970622937483516106031388260351129611499343243947443945728740108066649512572094064073391043461089 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G036082F02AtanDown * q11EdgeS003G036082F02AtanH0) + ((q11EdgeS003G036082F02AtanDown * q11EdgeS003G036082F02AtanP6) / (13 : Rat))) = N3.frac (216767457111600964340021539933255993983732105059283208945163970622937483516106031388260351129611499343243947443945728740108066649512572094064073391043461089) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((114059816899 : Int) * 549755813888 - (57029908449 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G036082F02AtanUp - q11EdgeS003G036082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((216767457111600964340021539933255993983732105059283208945163970622937483516106031388260351129611499343243947443945728740108066649512572094064073391043461089 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (216767457113508233809544433136144775006084985596425754563332693841937737493513866538747768967587833821495018893610637650052236589404139125103482310471925729 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G036082F02AtanDown * q11EdgeS003G036082F02AtanH0) + ((q11EdgeS003G036082F02AtanDown * q11EdgeS003G036082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G036082F02AtanUp - q11EdgeS003G036082F02AtanDown)) = N3.frac (216767457113508233809544433136144775006084985596425754563332693841937737493513866538747768967587833821495018893610637650052236589404139125103482310471925729) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G036082F02AtanSeries.lo = N3.frac (216767457111548985630571121427663886435908589919281664663023885500942840436617456147218099491571671984566629634971184725989645174649252537094628790509027359) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ed708a1ee3583b8b
  have hBridge52 : q11EdgeS003G036082F02AtanSeries.hi = N3.frac (216767457113508233809544433136144775006084985596425754563332693841937737493513866538747768967587833821495018893610637650052236589404139125103482310471925729) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6bd91aad05ec4e0a
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (216767457111548985630571121427663886435908589919281664663023885500942840436617456147218099491571671984566629634971184725989645174649252537094628790509027359 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (216767457111548985630571121427663886435908589919281664663023885500942840436617456147218099491571671984566629634971184725989645174649252537094628790509027359 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G036082F02AtanDown * q11EdgeS003G036082F02AtanH0) - ((q11EdgeS003G036082F02AtanDown * q11EdgeS003G036082F02AtanP6) / (13 : Rat))) = q11EdgeS003G036082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (216767457113508233809544433136144775006084985596425754563332693841937737493513866538747768967587833821495018893610637650052236589404139125103482310471925729 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (216767457113508233809544433136144775006084985596425754563332693841937737493513866538747768967587833821495018893610637650052236589404139125103482310471925729 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G036082F02AtanDown * q11EdgeS003G036082F02AtanH0) + ((q11EdgeS003G036082F02AtanDown * q11EdgeS003G036082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G036082F02AtanUp - q11EdgeS003G036082F02AtanDown)) = q11EdgeS003G036082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_df256a5c48239665 : q11EdgeS003G036082F02AtanShifted.lo = N3.frac (216767457111548985630571121427663886435908589919281664663023885500942840436617456147218099491571671984566629634971184725989645174649252537094628790509027359) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G036082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c1397e876e33aa0b : q11EdgeS003G036082F02AtanShifted.hi = N3.frac (216767457113508233809544433136144775006084985596425754563332693841937737493513866538747768967587833821495018893610637650052236589404139125103482310471925729) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G036082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082F02AtanShifted_exact : atanS q11EdgeS003G036082F02AtanReduced = q11EdgeS003G036082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G036082F02AtanReduced q11EdgeS003G036082F02AtanRatio q11EdgeS003G036082F02AtanIndex q11EdgeS003G036082F02AtanSeries q11EdgeS003G036082F02AtanShifted
    q11EdgeS003G036082F02AtanIndex_exact q11EdgeS003G036082F02AtanRatio_exact q11EdgeS003G036082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082F02AtanSeries.lo = N3.frac (216767457111548985630571121427663886435908589919281664663023885500942840436617456147218099491571671984566629634971184725989645174649252537094628790509027359) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ed708a1ee3583b8b
  have hBridge5 : q11EdgeS003G036082F02AtanSeries.hi = N3.frac (216767457113508233809544433136144775006084985596425754563332693841937737493513866538747768967587833821495018893610637650052236589404139125103482310471925729) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6bd91aad05ec4e0a
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (216767457111548985630571121427663886435908589919281664663023885500942840436617456147218099491571671984566629634971184725989645174649252537094628790509027359 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (216767457111548985630571121427663886435908589919281664663023885500942840436617456147218099491571671984566629634971184725989645174649252537094628790509027359 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G036082F02AtanSeries.lo) = N3.frac (216767457111548985630571121427663886435908589919281664663023885500942840436617456147218099491571671984566629634971184725989645174649252537094628790509027359) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (216767457113508233809544433136144775006084985596425754563332693841937737493513866538747768967587833821495018893610637650052236589404139125103482310471925729 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (216767457113508233809544433136144775006084985596425754563332693841937737493513866538747768967587833821495018893610637650052236589404139125103482310471925729 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G036082F02AtanSeries.hi) = N3.frac (216767457113508233809544433136144775006084985596425754563332693841937737493513866538747768967587833821495018893610637650052236589404139125103482310471925729) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G036082F02AtanShifted.lo = N3.frac (216767457111548985630571121427663886435908589919281664663023885500942840436617456147218099491571671984566629634971184725989645174649252537094628790509027359) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_df256a5c48239665
  have hBridge17 : q11EdgeS003G036082F02AtanShifted.hi = N3.frac (216767457113508233809544433136144775006084985596425754563332693841937737493513866538747768967587833821495018893610637650052236589404139125103482310471925729) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c1397e876e33aa0b
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (216767457111548985630571121427663886435908589919281664663023885500942840436617456147218099491571671984566629634971184725989645174649252537094628790509027359 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (216767457111548985630571121427663886435908589919281664663023885500942840436617456147218099491571671984566629634971184725989645174649252537094628790509027359 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G036082F02AtanSeries.lo) = q11EdgeS003G036082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (216767457113508233809544433136144775006084985596425754563332693841937737493513866538747768967587833821495018893610637650052236589404139125103482310471925729 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (216767457113508233809544433136144775006084985596425754563332693841937737493513866538747768967587833821495018893610637650052236589404139125103482310471925729 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G036082F02AtanSeries.hi) = q11EdgeS003G036082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G036082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_cd2421ccb2e7ec78 : q11EdgeS003G036082F02AtanPositive.lo = N3.frac (58694734146134825740558836079581381585470642792309727569212102113434495544253017248556954473596287421140652057297507862503524921171018452104274934850014150286061387077219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G036082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4f1a612018905258 : q11EdgeS003G036082F02AtanPositive.hi = N3.frac (58694734146172195434113879042679789525537984499806795125682766254953661388036763763865624617728131281216230365753505122029745464867465576727870711143400198813367408568733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G036082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082F02AtanPositive_exact : atanP q11EdgeS003G036082F02AtanMagnitude = q11EdgeS003G036082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G036082F02AtanMagnitude q11EdgeS003G036082F02AtanReduced q11EdgeS003G036082F02AtanShifted q11EdgeS003G036082F02AtanPositive
    q11EdgeS003G036082F02AtanReduced_exact q11EdgeS003G036082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082F02AtanMagnitude = N3.frac (392837418961834026149) (40751696431250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40751696431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40751696431249999999 rfl
  have hInt7 : (1 : Int) * 40751696431250000000 < (392837418961834026149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 352085722530584026148 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G036082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G036082F02AtanShifted.lo = N3.frac (216767457111548985630571121427663886435908589919281664663023885500942840436617456147218099491571671984566629634971184725989645174649252537094628790509027359) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_df256a5c48239665
  have hBridge24 : q11EdgeS003G036082F02AtanShifted.hi = N3.frac (216767457113508233809544433136144775006084985596425754563332693841937737493513866538747768967587833821495018893610637650052236589404139125103482310471925729) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c1397e876e33aa0b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (216767457113508233809544433136144775006084985596425754563332693841937737493513866538747768967587833821495018893610637650052236589404139125103482310471925729 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (58694734146134825740558836079581381585470642792309727569212102113434495544253017248556954473596287421140652057297507862503524921171018452104274934850014150286061387077219 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G036082F02AtanShifted.hi) = N3.frac (58694734146134825740558836079581381585470642792309727569212102113434495544253017248556954473596287421140652057297507862503524921171018452104274934850014150286061387077219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (216767457111548985630571121427663886435908589919281664663023885500942840436617456147218099491571671984566629634971184725989645174649252537094628790509027359 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (58694734146172195434113879042679789525537984499806795125682766254953661388036763763865624617728131281216230365753505122029745464867465576727870711143400198813367408568733 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G036082F02AtanShifted.lo) = N3.frac (58694734146172195434113879042679789525537984499806795125682766254953661388036763763865624617728131281216230365753505122029745464867465576727870711143400198813367408568733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G036082F02AtanPositive.lo = N3.frac (58694734146134825740558836079581381585470642792309727569212102113434495544253017248556954473596287421140652057297507862503524921171018452104274934850014150286061387077219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cd2421ccb2e7ec78
  have hBridge46 : q11EdgeS003G036082F02AtanPositive.hi = N3.frac (58694734146172195434113879042679789525537984499806795125682766254953661388036763763865624617728131281216230365753505122029745464867465576727870711143400198813367408568733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4f1a612018905258
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (58694734146134825740558836079581381585470642792309727569212102113434495544253017248556954473596287421140652057297507862503524921171018452104274934850014150286061387077219 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (58694734146134825740558836079581381585470642792309727569212102113434495544253017248556954473596287421140652057297507862503524921171018452104274934850014150286061387077219 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G036082F02AtanShifted.hi) = q11EdgeS003G036082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (58694734146172195434113879042679789525537984499806795125682766254953661388036763763865624617728131281216230365753505122029745464867465576727870711143400198813367408568733 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (58694734146172195434113879042679789525537984499806795125682766254953661388036763763865624617728131281216230365753505122029745464867465576727870711143400198813367408568733 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G036082F02AtanShifted.lo) = q11EdgeS003G036082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G036082F02AtanValue_exact : atanI q11EdgeS003G036082F02AtanArgument = q11EdgeS003G036082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G036082F02AtanArgument q11EdgeS003G036082F02AtanMagnitude q11EdgeS003G036082F02AtanPositive q11EdgeS003G036082F02AtanValue
    q11EdgeS003G036082F02AtanMagnitude_exact q11EdgeS003G036082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082F02AtanArgument = N3.frac (392837418961834026149) (40751696431250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40751696431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40751696431249999999 rfl
  have hInt7 : (0 : Int) * 40751696431250000000 ≤ (392837418961834026149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 392837418961834026149 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G036082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G036082F02AtanPositive.lo = N3.frac (58694734146134825740558836079581381585470642792309727569212102113434495544253017248556954473596287421140652057297507862503524921171018452104274934850014150286061387077219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cd2421ccb2e7ec78
  have hBridge10 : q11EdgeS003G036082F02AtanPositive.hi = N3.frac (58694734146172195434113879042679789525537984499806795125682766254953661388036763763865624617728131281216230365753505122029745464867465576727870711143400198813367408568733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4f1a612018905258
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1613455532516 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (58694734146134825740558836079581381585470642792309727569212102113434495544253017248556954473596287421140652057297507862503524921171018452104274934850014150286061387077219 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6397711701950408565447931649645440500152794776107515160114683185470551962182248939578254244484450175644483437761648891107174375249529636927572908816051749133473697234944 rfl
  have hInt13 : (58694734146134825740558836079581381585470642792309727569212102113434495544253017248556954473596287421140652057297507862503524921171018452104274934850014150286061387077219 : Int) * 1099511627776 < ((1613455532516 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 33600628123538336696798197336248440742142843506230227201613523106817411052967643997899203792847459752432147065310709886727621447534055305044861858236748250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS003G036082F02AtanPositive.lo) = N3.frac (1613455532516) 1099511627776 := root129_rdn_cert (1613455532516 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1613455532518 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (58694734146172195434113879042679789525537984499806795125682766254953661388036763763865624617728131281216230365753505122029745464867465576727870711143400198813367408568733 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7487784466657247913146617321277491125173168255468504631918139293550250925835969262356973155122824562578025025759162666124692575270467985534384100790023023354471207927807 rfl
  have hInt17 : (58694734146172195434113879042679789525537984499806795125682766254953661388036763763865624617728131281216230365753505122029745464867465576727870711143400198813367408568733 : Int) * 1099511627776 ≤ (1613455532518 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 32510555358831497349099511664616390117122470026869237729810066998737712089313923675120484882209085365498605477313196111710103247513116956438050666262776976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS003G036082F02AtanPositive.hi) = N3.frac (1613455532518) 1099511627776 := root129_rup_cert (1613455532518 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G036082F02AtanValue.lo = N3.frac (403363883129) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G036082F02AtanValue.hi = N3.frac (806727766259) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1613455532516 : Int) * 274877906944 = (403363883129 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G036082F02AtanPositive.lo) = q11EdgeS003G036082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1613455532518 : Int) * 549755813888 = (806727766259 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G036082F02AtanPositive.hi) = q11EdgeS003G036082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G036082F02 : EV := ⟨⟨((118601464429 : Rat) / 34359738368), ((3795246862287 : Rat) / 1099511627776)⟩, ⟨((3452145487849 : Rat) / 2199023255552), ((1726072744041 : Rat) / 1099511627776)⟩, ⟨((403363883129 : Rat) / 274877906944), ((806727766259 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G036082F02AtU_exact : edge q11EdgeS003G036082F02U q11EdgeS003G036082Y = q11EdgeS003G036082F02 := by
  refine q11Edge082_exact q11EdgeS003G036082F02U q11EdgeS003G036082Y q11EdgeS003G036082F02LogArgument q11EdgeS003G036082F02AtanArgument q11EdgeS003G036082F02LogValue q11EdgeS003G036082F02AtanValue q11EdgeS003G036082F02
    q11EdgeS003G036082F02LogArgument_exact q11EdgeS003G036082F02AtanArgument_exact q11EdgeS003G036082F02LogValue_exact q11EdgeS003G036082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082F02U = N3.frac (392837418961834026149) (82178501983928005000) := rfl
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
  have hInt18 : (0 : Int) * 82178501983928005000 ≤ (392837418961834026149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 392837418961834026149 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G036082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (16435700396785601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16435700396785600 rfl
  have hInt22 : (0 : Int) * 16435700396785601 ≤ (8150339286250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8150339286250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G036082F02LogValue.lo = N3.frac (3452145487849) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G036082F02LogValue.hi = N3.frac (1726072744041) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3452145487849 : Int) * (2199023255552 : Int) = (3452145487849 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082F02LogValue.lo) = N3.frac (3452145487849) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1726072744041 : Int) * (1099511627776 : Int) = (1726072744041 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082F02LogValue.hi) = N3.frac (1726072744041) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G036082F02AtanValue.lo = N3.frac (403363883129) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G036082F02AtanValue.hi = N3.frac (806727766259) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3452145487849 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1253122232297 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082F02LogValue.lo) - (1 : Rat)) = N3.frac (1253122232297) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (180712436969083852335884533760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (392837418961834026149 : Int) * (1253122232297 : Int) * (180712436969083852335884533760000 : Int) = (492273303379245291093045950334253 : Int) * 82178501983928005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G036082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082F02LogValue.lo) - (1 : Rat))) = N3.frac (492273303379245291093045950334253) (180712436969083852335884533760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (16435700396785601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (282363182764193519274819584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (8150339286250000 : Int) * (403363883129 : Int) * (282363182764193519274819584 : Int) = (205472031457540142292265625 : Int) * 16435700396785601 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G036082Y * q11EdgeS003G036082F02AtanValue.lo) = N3.frac (205472031457540142292265625) (282363182764193519274819584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (180712436969083852335884533760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (282363182764193519274819584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (180712436969083852335884533760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((492273303379245291093045950334253 : Int) * 282363182764193519274819584 + (205472031457540142292265625 : Int) * 180712436969083852335884533760000) * (180712436969083852335884533760000 : Int) = (623775403512070982160095950334253 : Int) * 180712436969083852335884533760000 * 282363182764193519274819584 := rfl
  have hBridge57 : ((q11EdgeS003G036082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082F02AtanValue.lo)) = N3.frac (623775403512070982160095950334253) (180712436969083852335884533760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1726072744041 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (626561116265 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082F02LogValue.hi) - (1 : Rat)) = N3.frac (626561116265) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (18071243696908385233588453376000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (392837418961834026149 : Int) * (626561116265 : Int) * (18071243696908385233588453376000 : Int) = (49227330347077640971115327842697 : Int) * 82178501983928005000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G036082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082F02LogValue.hi) - (1 : Rat))) = N3.frac (49227330347077640971115327842697) (18071243696908385233588453376000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (16435700396785601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (564726365528387038549639168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (8150339286250000 : Int) * (806727766259 : Int) * (564726365528387038549639168 : Int) = (410944062915589680789921875 : Int) * 16435700396785601 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G036082Y * q11EdgeS003G036082F02AtanValue.hi) = N3.frac (410944062915589680789921875) (564726365528387038549639168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (18071243696908385233588453376000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (564726365528387038549639168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (18071243696908385233588453376000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((49227330347077640971115327842697 : Int) * 564726365528387038549639168 + (410944062915589680789921875 : Int) * 18071243696908385233588453376000) * (18071243696908385233588453376000 : Int) = (62377540360376510756392827842697 : Int) * 18071243696908385233588453376000 * 564726365528387038549639168 := rfl
  have hBridge77 : ((q11EdgeS003G036082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082F02AtanValue.hi)) = N3.frac (62377540360376510756392827842697) (18071243696908385233588453376000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (180712436969083852335884533760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3795246861728 : Int) * 180712436969083852335884533760000 ≤ (623775403512070982160095950334253 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53894122655816072747699381731328 rfl
  have hInt80 : (623775403512070982160095950334253 : Int) * 1099511627776 < ((3795246861728 : Int)+1) * 180712436969083852335884533760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126818314313267779588185152028671 rfl
  have hBridge81 : (rdn ((q11EdgeS003G036082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082F02AtanValue.lo))) = N3.frac (3795246861728) 1099511627776 := root129_rdn_cert (3795246861728 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (18071243696908385233588453376000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3795246862287 : Int)-1) * 18071243696908385233588453376000 < (62377540360376510756392827842697 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3511137417138287911909166415871 rfl
  have hInt84 : (62377540360376510756392827842697 : Int) * 1099511627776 ≤ (3795246862287 : Int) * 18071243696908385233588453376000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14560106279770097321679286960128 rfl
  have hBridge85 : (rup ((q11EdgeS003G036082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082F02AtanValue.hi))) = N3.frac (3795246862287) 1099511627776 := root129_rup_cert (3795246862287 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G036082F02.g.lo = N3.frac (118601464429) (34359738368) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3795246861728 : Int) * 34359738368 = (118601464429 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G036082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082F02AtanValue.lo))) = q11EdgeS003G036082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G036082F02.g.hi = N3.frac (3795246862287) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3795246862287 : Int) * 1099511627776 = (3795246862287 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G036082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082F02AtanValue.hi))) = q11EdgeS003G036082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G036082F02.l.lo = N3.frac (3452145487849) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3452145487849 : Int) * 2199023255552 = (3452145487849 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082F02LogValue.lo) = q11EdgeS003G036082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G036082F02.l.hi = N3.frac (1726072744041) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1726072744041 : Int) * 1099511627776 = (1726072744041 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082F02LogValue.hi) = q11EdgeS003G036082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G036082F02.a.lo = N3.frac (403363883129) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (403363883129 : Int) * 274877906944 = (403363883129 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G036082F02AtanValue.lo = q11EdgeS003G036082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G036082F02.a.hi = N3.frac (806727766259) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (806727766259 : Int) * 549755813888 = (806727766259 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G036082F02AtanValue.hi = q11EdgeS003G036082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G036082F02_exact : edge (q11EdgeS003G036082X + frequencyEdge 2) q11EdgeS003G036082Y = q11EdgeS003G036082F02 := by
  rw [q11EdgeS003G036082F02U_exact]
  exact q11EdgeS003G036082F02AtU_exact

end Li2Lean.P0.Q11Data
end
