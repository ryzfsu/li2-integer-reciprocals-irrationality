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
def q11EdgeS003G036082F00U : Rat := ((228480414993978016149 : Rat) / 82178501983928005000)
def q11EdgeS003G036082F00LogArgument : Rat := ((53864000797845168247213270459501704790201 : Rat) / 6753306188322459053755329023280025000000)
def q11EdgeS003G036082F00AtanArgument : Rat := ((32640059284854002307 : Rat) / 5821670918750000000)
theorem q11EdgeS003G036082F00U_exact : q11EdgeS003G036082X + frequencyEdge 0 = q11EdgeS003G036082F00U := by
  have hBridge1 : q11EdgeS003G036082X = N3.frac (187391164002014013649) (82178501983928005000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187391164002014013649 : Int) * 2 + (1 : Int) * 82178501983928005000) * (82178501983928005000 : Int) = (228480414993978016149 : Int) * 82178501983928005000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G036082X + frequencyEdge 0) = N3.frac (228480414993978016149) (82178501983928005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G036082F00U = N3.frac (228480414993978016149) (82178501983928005000) := rfl
  have hInt9 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (228480414993978016149 : Int) * 82178501983928005000 = (228480414993978016149 : Int) * 82178501983928005000 := rfl
  have hBridge12 : (q11EdgeS003G036082X + frequencyEdge 0) = q11EdgeS003G036082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G036082F00LogArgument_exact : q11EdgeS003G036082F00U ^ 2 + q11EdgeS003G036082Y ^ 2 = q11EdgeS003G036082F00LogArgument := by
  have hBridge1 : q11EdgeS003G036082F00U = N3.frac (228480414993978016149) (82178501983928005000) := rfl
  have hInt2 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (228480414993978016149 : Int) * (228480414993978016149 : Int) * (6753306188322459053755329023280025000000 : Int) = (52203300035820414261236707959501704790201 : Int) * 82178501983928005000 * 82178501983928005000 := rfl
  have hBridge6 : (q11EdgeS003G036082F00U * q11EdgeS003G036082F00U) = N3.frac (52203300035820414261236707959501704790201) (6753306188322459053755329023280025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082F00U ^ 2) = (q11EdgeS003G036082F00U * q11EdgeS003G036082F00U) := pow_two q11EdgeS003G036082F00U
  have hBridge8 : (q11EdgeS003G036082F00U ^ 2) = N3.frac (52203300035820414261236707959501704790201) (6753306188322459053755329023280025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((52203300035820414261236707959501704790201 : Int) * 270132247532898362150213160931201 + (66428030480990159439062500000000 : Int) * 6753306188322459053755329023280025000000) * (6753306188322459053755329023280025000000 : Int) = (53864000797845168247213270459501704790201 : Int) * 6753306188322459053755329023280025000000 * 270132247532898362150213160931201 := rfl
  have hBridge21 : ((q11EdgeS003G036082F00U ^ 2) + (q11EdgeS003G036082Y ^ 2)) = N3.frac (53864000797845168247213270459501704790201) (6753306188322459053755329023280025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G036082F00LogArgument = N3.frac (53864000797845168247213270459501704790201) (6753306188322459053755329023280025000000) := rfl
  have hInt23 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (53864000797845168247213270459501704790201 : Int) * 6753306188322459053755329023280025000000 = (53864000797845168247213270459501704790201 : Int) * 6753306188322459053755329023280025000000 := rfl
  have hBridge26 : ((q11EdgeS003G036082F00U ^ 2) + (q11EdgeS003G036082Y ^ 2)) = q11EdgeS003G036082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G036082F00AtanArgument_exact : q11EdgeS003G036082F00U / q11EdgeS003G036082Y = q11EdgeS003G036082F00AtanArgument := by
  have hBridge1 : q11EdgeS003G036082F00U = N3.frac (228480414993978016149) (82178501983928005000) := rfl
  have hBridge2 : q11EdgeS003G036082Y = N3.frac (8150339286250000) (16435700396785601) := rfl
  have hInt3 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (16435700396785601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5821670918750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8150339286250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (228480414993978016149 : Int) * 16435700396785601 * (5821670918750000000 : Int) = (32640059284854002307 : Int) * 82178501983928005000 * (8150339286250000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G036082F00U / q11EdgeS003G036082Y) = N3.frac (32640059284854002307) (5821670918750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G036082F00AtanArgument = N3.frac (32640059284854002307) (5821670918750000000) := rfl
  have hInt10 : (5821670918750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5821670918750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (32640059284854002307 : Int) * 5821670918750000000 = (32640059284854002307 : Int) * 5821670918750000000 := rfl
  have hBridge13 : (q11EdgeS003G036082F00U / q11EdgeS003G036082Y) = q11EdgeS003G036082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G036082F00LogK : Int := 3
def q11EdgeS003G036082F00LogDown : Rat := ((548102787955 : Rat) / 549755813888)
def q11EdgeS003G036082F00LogUp : Rat := ((1096205575911 : Rat) / 1099511627776)
def q11EdgeS003G036082F00LogY : Rat := ((-1653025933 : Rat) / 1097858601843)
theorem q11EdgeS003G036082F00LogK_exact : logRed q11EdgeS003G036082F00LogArgument = q11EdgeS003G036082F00LogK := by
  have hBridge1 : q11EdgeS003G036082F00LogArgument = N3.frac (53864000797845168247213270459501704790201) (6753306188322459053755329023280025000000) := rfl
  have hInt2 : (6753306188322459053755329023280025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (788197567396928692582714055689678249801 : Int) * 53864000797845168247213270459501704790201 + (-6286620688477009730777681730568861422543 : Int) * 6753306188322459053755329023280025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G036082F00LogArgument.num = (53864000797845168247213270459501704790201 : Int) ∧ q11EdgeS003G036082F00LogArgument.den = (6753306188322459053755329023280025000000 : Nat) := N3.canonical hInt2 (788197567396928692582714055689678249801) (-6286620688477009730777681730568861422543) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 53864000797845168247213270459501704790201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (53864000797845168247213270459501704790201 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 53864000797845168247213270459501704790201 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6753306188322459053755329023280025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6753306188322459053755329023280025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6753306188322459053755329023280025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (54026449506579672430042632186240200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (53864000797845168247213270459501704790201 : Int) * 1 * (54026449506579672430042632186240200000000 : Int) = (53864000797845168247213270459501704790201 : Int) * 6753306188322459053755329023280025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS003G036082F00LogArgument / pow2z (3 : Int)) = N3.frac (53864000797845168247213270459501704790201) (54026449506579672430042632186240200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (54026449506579672430042632186240200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54026449506579672430042632186240199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (53864000797845168247213270459501704790201 : Int) * 3 ≤ (4 : Int) * 54026449506579672430042632186240200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54513795632783184978530717366455685629397 rfl
  have hBridge42 : (q11EdgeS003G036082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (54026449506579672430042632186240200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54026449506579672430042632186240199999999 rfl
  have hInt45 : (2 : Int) * 54026449506579672430042632186240200000000 ≤ (53864000797845168247213270459501704790201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53539103380376159881554547006024714370603 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G036082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 132 = 3 := rfl
  have he : (Nat.log2 q11EdgeS003G036082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G036082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 53864000797845168247213270459501704790201 : Int) - (Nat.log2 6753306188322459053755329023280025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G036082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS003G036082F00LogDown_exact : rdn (q11EdgeS003G036082F00LogArgument / pow2z q11EdgeS003G036082F00LogK) = q11EdgeS003G036082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G036082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G036082F00LogK]
  have hBridge8 : pow2z q11EdgeS003G036082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082F00LogArgument = N3.frac (53864000797845168247213270459501704790201) (6753306188322459053755329023280025000000) := rfl
  have hInt10 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (54026449506579672430042632186240200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (53864000797845168247213270459501704790201 : Int) * 1 * (54026449506579672430042632186240200000000 : Int) = (53864000797845168247213270459501704790201 : Int) * 6753306188322459053755329023280025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082F00LogArgument / pow2z q11EdgeS003G036082F00LogK) = N3.frac (53864000797845168247213270459501704790201) (54026449506579672430042632186240200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (54026449506579672430042632186240200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1096205575910 : Int) * 54026449506579672430042632186240200000000 ≤ (53864000797845168247213270459501704790201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33798502236018977185514101127336084222976 rfl
  have hInt18 : (53864000797845168247213270459501704790201 : Int) * 1099511627776 < ((1096205575910 : Int)+1) * 54026449506579672430042632186240200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20227947270560695244528531058904115777023 rfl
  have hBridge19 : (rdn (q11EdgeS003G036082F00LogArgument / pow2z q11EdgeS003G036082F00LogK)) = N3.frac (1096205575910) 1099511627776 := root129_rdn_cert (1096205575910 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G036082F00LogDown = N3.frac (548102787955) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1096205575910 : Int) * 549755813888 = (548102787955 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G036082F00LogArgument / pow2z q11EdgeS003G036082F00LogK)) = q11EdgeS003G036082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G036082F00LogUp_exact : rup (q11EdgeS003G036082F00LogArgument / pow2z q11EdgeS003G036082F00LogK) = q11EdgeS003G036082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G036082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G036082F00LogK]
  have hBridge8 : pow2z q11EdgeS003G036082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082F00LogArgument = N3.frac (53864000797845168247213270459501704790201) (6753306188322459053755329023280025000000) := rfl
  have hInt10 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (54026449506579672430042632186240200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (53864000797845168247213270459501704790201 : Int) * 1 * (54026449506579672430042632186240200000000 : Int) = (53864000797845168247213270459501704790201 : Int) * 6753306188322459053755329023280025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082F00LogArgument / pow2z q11EdgeS003G036082F00LogK) = N3.frac (53864000797845168247213270459501704790201) (54026449506579672430042632186240200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (54026449506579672430042632186240200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1096205575911 : Int)-1) * 54026449506579672430042632186240200000000 < (53864000797845168247213270459501704790201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33798502236018977185514101127336084222975 rfl
  have hInt18 : (53864000797845168247213270459501704790201 : Int) * 1099511627776 ≤ (1096205575911 : Int) * 54026449506579672430042632186240200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20227947270560695244528531058904115777024 rfl
  have hBridge19 : (rup (q11EdgeS003G036082F00LogArgument / pow2z q11EdgeS003G036082F00LogK)) = N3.frac (1096205575911) 1099511627776 := root129_rup_cert (1096205575911 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G036082F00LogUp = N3.frac (1096205575911) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1096205575911 : Int) * 1099511627776 = (1096205575911 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G036082F00LogArgument / pow2z q11EdgeS003G036082F00LogK)) = q11EdgeS003G036082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G036082F00LogY_exact : logCoordinate q11EdgeS003G036082F00LogDown = q11EdgeS003G036082F00LogY := by
  have hBridge1 : q11EdgeS003G036082F00LogDown = N3.frac (548102787955) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((548102787955 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-1653025933 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G036082F00LogDown - (1 : Rat)) = N3.frac (-1653025933) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((548102787955 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1097858601843 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G036082F00LogDown + (1 : Rat)) = N3.frac (1097858601843) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1097858601843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1097858601843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-1653025933 : Int) * 549755813888 * (1097858601843 : Int) = (-1653025933 : Int) * 549755813888 * (1097858601843 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G036082F00LogDown - (1 : Rat)) / (q11EdgeS003G036082F00LogDown + (1 : Rat))) = N3.frac (-1653025933) (1097858601843) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G036082F00LogDown = ((q11EdgeS003G036082F00LogDown - (1 : Rat)) / (q11EdgeS003G036082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G036082F00LogDown = N3.frac (-1653025933) (1097858601843) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G036082F00LogY = N3.frac (-1653025933) (1097858601843) := rfl
  have hInt23 : (1097858601843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1097858601843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-1653025933 : Int) * 1097858601843 = (-1653025933 : Int) * 1097858601843 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G036082F00LogDown = q11EdgeS003G036082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G036082F00LogH0 : Rat := ((326440393507984526734360965975388824876709628397585782226696751350131546500316452340783450198429178594514243426279856238116 : Rat) / 326440146819193585274954148139188464092318626746552940270964043805428849143929764998840988076843536913887775855986633141955)
def q11EdgeS003G036082F00LogH1 : Rat := ((90279694875995751589549031807306286651781091563318180831998533398562456854994174553154839621209849 : Rat) / 270838716219848331421377672947065291354137504846116067493178187070433721771871499187454433364294795)
def q11EdgeS003G036082F00LogH2 : Rat := ((44941610094917758177367139672461988671975158023281586034745949881677357856 : Rat) / 224707686595436212742025640160470794900297435869333585815723172216093255955)
def q11EdgeS003G036082F00LogH3 : Rat := ((5326695021872560630000444934664644173117974845197 : Rat) / 37286799405802514762495314587025479208881834216159)
def q11EdgeS003G036082F00LogH4 : Rat := ((491046414759257458061020 : Rat) / 4419409535349111610987713)
def q11EdgeS003G036082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G036082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G036082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G036082F00LogP1 : Rat := ((2732494735170520489 : Rat) / 1205293509640666802996649)
def q11EdgeS003G036082F00LogP2 : Rat := ((7466527477734612901833328067168799121 : Rat) / 1452732444381916159577739529364629060086305229201)
def q11EdgeS003G036082F00LogP3 : Rat := ((20402247022915855398157883595312798052916176406655690169 : Rat) / 1750968986457944514872927066185486713508811188592209759603037705579947449)
def q11EdgeS003G036082F00LogP4 : Rat := ((55749032575766000362534151491282263367589519859459406621456951357250372641 : Rat) / 2110431554959857127958787061925184088473798739060644681765024834315067961858738954707437143098401)
def q11EdgeS003G036082F00LogP5 : Rat := ((152333938004130436878729208139014683842315263443618920217065486905578424556208092373175541449 : Rat) / 2543689455733975989155486868617052966953132156466646287825693847834510512809842324666293413585793794134190461215480258249)
def q11EdgeS003G036082F00LogP6 : Rat := ((416251683584078884624137400846921309957263591436798666454086222324770480201595653757270034137397834825723248561 : Rat) / 3065892391537561481912335226563713636263510014531213230742976625712954594320364728461432826834026136194432564949000566361036964667468133601607601)
theorem q11EdgeS003G036082F00LogH6_exact : hsum (q11EdgeS003G036082F00LogY ^ 2) 6 0 = q11EdgeS003G036082F00LogH6 := by
  have hBridge1 : q11EdgeS003G036082F00LogY = N3.frac (-1653025933) (1097858601843) := rfl
  have hInt2 : (1097858601843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1097858601843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1205293509640666802996649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1653025933 : Int) * (-1653025933 : Int) * (1205293509640666802996649 : Int) = (2732494735170520489 : Int) * 1097858601843 * 1097858601843 := rfl
  have hBridge6 : (q11EdgeS003G036082F00LogY * q11EdgeS003G036082F00LogY) = N3.frac (2732494735170520489) (1205293509640666802996649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082F00LogY ^ 2) = (q11EdgeS003G036082F00LogY * q11EdgeS003G036082F00LogY) := pow_two q11EdgeS003G036082F00LogY
  have hBridge8 : (q11EdgeS003G036082F00LogY ^ 2) = N3.frac (2732494735170520489) (1205293509640666802996649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G036082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G036082F00LogH5_exact : hsum (q11EdgeS003G036082F00LogY ^ 2) 5 1 = q11EdgeS003G036082F00LogH5 := by
  have hBridge1 : q11EdgeS003G036082F00LogY = N3.frac (-1653025933) (1097858601843) := rfl
  have hInt2 : (1097858601843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1097858601843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1205293509640666802996649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1653025933 : Int) * (-1653025933 : Int) * (1205293509640666802996649 : Int) = (2732494735170520489 : Int) * 1097858601843 * 1097858601843 := rfl
  have hBridge6 : (q11EdgeS003G036082F00LogY * q11EdgeS003G036082F00LogY) = N3.frac (2732494735170520489) (1205293509640666802996649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082F00LogY ^ 2) = (q11EdgeS003G036082F00LogY * q11EdgeS003G036082F00LogY) := pow_two q11EdgeS003G036082F00LogY
  have hBridge8 : (q11EdgeS003G036082F00LogY ^ 2) = N3.frac (2732494735170520489) (1205293509640666802996649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1205293509640666802996649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2732494735170520489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1205293509640666802996649 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G036082F00LogY ^ 2) * q11EdgeS003G036082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G036082F00LogY ^ 2) * q11EdgeS003G036082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G036082F00LogY ^ 2) * q11EdgeS003G036082F00LogH6)) = q11EdgeS003G036082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082F00LogY ^ 2) 5 0 q11EdgeS003G036082F00LogH6 q11EdgeS003G036082F00LogH5 q11EdgeS003G036082F00LogH6_exact hBridge32
theorem q11EdgeS003G036082F00LogH4_exact : hsum (q11EdgeS003G036082F00LogY ^ 2) 4 2 = q11EdgeS003G036082F00LogH4 := by
  have hBridge1 : q11EdgeS003G036082F00LogY = N3.frac (-1653025933) (1097858601843) := rfl
  have hInt2 : (1097858601843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1097858601843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1205293509640666802996649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1653025933 : Int) * (-1653025933 : Int) * (1205293509640666802996649 : Int) = (2732494735170520489 : Int) * 1097858601843 * 1097858601843 := rfl
  have hBridge6 : (q11EdgeS003G036082F00LogY * q11EdgeS003G036082F00LogY) = N3.frac (2732494735170520489) (1205293509640666802996649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082F00LogY ^ 2) = (q11EdgeS003G036082F00LogY * q11EdgeS003G036082F00LogY) := pow_two q11EdgeS003G036082F00LogY
  have hBridge8 : (q11EdgeS003G036082F00LogY ^ 2) = N3.frac (2732494735170520489) (1205293509640666802996649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082F00LogH4 = N3.frac (491046414759257458061020) (4419409535349111610987713) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1205293509640666802996649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13258228606047334832963139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2732494735170520489 : Int) * (1 : Int) * (13258228606047334832963139 : Int) = (2732494735170520489 : Int) * 1205293509640666802996649 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G036082F00LogY ^ 2) * q11EdgeS003G036082F00LogH5) = N3.frac (2732494735170520489) (13258228606047334832963139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13258228606047334832963139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4419409535349111610987713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13258228606047334832963139 + (2732494735170520489 : Int) * 9) * (4419409535349111610987713 : Int) = (491046414759257458061020 : Int) * 9 * 13258228606047334832963139 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G036082F00LogY ^ 2) * q11EdgeS003G036082F00LogH5)) = N3.frac (491046414759257458061020) (4419409535349111610987713) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4419409535349111610987713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4419409535349111610987713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (491046414759257458061020 : Int) * 4419409535349111610987713 = (491046414759257458061020 : Int) * 4419409535349111610987713 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G036082F00LogY ^ 2) * q11EdgeS003G036082F00LogH5)) = q11EdgeS003G036082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082F00LogY ^ 2) 4 1 q11EdgeS003G036082F00LogH5 q11EdgeS003G036082F00LogH4 q11EdgeS003G036082F00LogH5_exact hBridge32
theorem q11EdgeS003G036082F00LogH3_exact : hsum (q11EdgeS003G036082F00LogY ^ 2) 3 3 = q11EdgeS003G036082F00LogH3 := by
  have hBridge1 : q11EdgeS003G036082F00LogY = N3.frac (-1653025933) (1097858601843) := rfl
  have hInt2 : (1097858601843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1097858601843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1205293509640666802996649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1653025933 : Int) * (-1653025933 : Int) * (1205293509640666802996649 : Int) = (2732494735170520489 : Int) * 1097858601843 * 1097858601843 := rfl
  have hBridge6 : (q11EdgeS003G036082F00LogY * q11EdgeS003G036082F00LogY) = N3.frac (2732494735170520489) (1205293509640666802996649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082F00LogY ^ 2) = (q11EdgeS003G036082F00LogY * q11EdgeS003G036082F00LogY) := pow_two q11EdgeS003G036082F00LogY
  have hBridge8 : (q11EdgeS003G036082F00LogY ^ 2) = N3.frac (2732494735170520489) (1205293509640666802996649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082F00LogH3 = N3.frac (5326695021872560630000444934664644173117974845197) (37286799405802514762495314587025479208881834216159) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082F00LogH4 = N3.frac (491046414759257458061020) (4419409535349111610987713) := rfl
  have hInt19 : (1205293509640666802996649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4419409535349111610987713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5326685629400359251785044941003639886983119173737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2732494735170520489 : Int) * (491046414759257458061020 : Int) * (5326685629400359251785044941003639886983119173737 : Int) = (1341781743054030771427665857755162122238780 : Int) * 1205293509640666802996649 * 4419409535349111610987713 := rfl
  have hBridge23 : ((q11EdgeS003G036082F00LogY ^ 2) * q11EdgeS003G036082F00LogH4) = N3.frac (1341781743054030771427665857755162122238780) (5326685629400359251785044941003639886983119173737) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5326685629400359251785044941003639886983119173737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37286799405802514762495314587025479208881834216159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5326685629400359251785044941003639886983119173737 + (1341781743054030771427665857755162122238780 : Int) * 7) * (37286799405802514762495314587025479208881834216159 : Int) = (5326695021872560630000444934664644173117974845197 : Int) * 7 * 5326685629400359251785044941003639886983119173737 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G036082F00LogY ^ 2) * q11EdgeS003G036082F00LogH4)) = N3.frac (5326695021872560630000444934664644173117974845197) (37286799405802514762495314587025479208881834216159) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37286799405802514762495314587025479208881834216159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37286799405802514762495314587025479208881834216159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5326695021872560630000444934664644173117974845197 : Int) * 37286799405802514762495314587025479208881834216159 = (5326695021872560630000444934664644173117974845197 : Int) * 37286799405802514762495314587025479208881834216159 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G036082F00LogY ^ 2) * q11EdgeS003G036082F00LogH4)) = q11EdgeS003G036082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082F00LogY ^ 2) 3 2 q11EdgeS003G036082F00LogH4 q11EdgeS003G036082F00LogH3 q11EdgeS003G036082F00LogH4_exact hBridge32
theorem q11EdgeS003G036082F00LogH2_exact : hsum (q11EdgeS003G036082F00LogY ^ 2) 2 4 = q11EdgeS003G036082F00LogH2 := by
  have hBridge1 : q11EdgeS003G036082F00LogY = N3.frac (-1653025933) (1097858601843) := rfl
  have hInt2 : (1097858601843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1097858601843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1205293509640666802996649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1653025933 : Int) * (-1653025933 : Int) * (1205293509640666802996649 : Int) = (2732494735170520489 : Int) * 1097858601843 * 1097858601843 := rfl
  have hBridge6 : (q11EdgeS003G036082F00LogY * q11EdgeS003G036082F00LogY) = N3.frac (2732494735170520489) (1205293509640666802996649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082F00LogY ^ 2) = (q11EdgeS003G036082F00LogY * q11EdgeS003G036082F00LogY) := pow_two q11EdgeS003G036082F00LogY
  have hBridge8 : (q11EdgeS003G036082F00LogY ^ 2) = N3.frac (2732494735170520489) (1205293509640666802996649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082F00LogH2 = N3.frac (44941610094917758177367139672461988671975158023281586034745949881677357856) (224707686595436212742025640160470794900297435869333585815723172216093255955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082F00LogH3 = N3.frac (5326695021872560630000444934664644173117974845197) (37286799405802514762495314587025479208881834216159) := rfl
  have hInt19 : (1205293509640666802996649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37286799405802514762495314587025479208881834216159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44941537319087242548405128032094158980059487173866717163144634443218651191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2732494735170520489 : Int) * (5326695021872560630000444934664644173117974845197 : Int) * (44941537319087242548405128032094158980059487173866717163144634443218651191 : Int) = (14555166103125792402328073565938383134169882973774320263087691741333 : Int) * 1205293509640666802996649 * 37286799405802514762495314587025479208881834216159 := rfl
  have hBridge23 : ((q11EdgeS003G036082F00LogY ^ 2) * q11EdgeS003G036082F00LogH3) = N3.frac (14555166103125792402328073565938383134169882973774320263087691741333) (44941537319087242548405128032094158980059487173866717163144634443218651191) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44941537319087242548405128032094158980059487173866717163144634443218651191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (224707686595436212742025640160470794900297435869333585815723172216093255955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44941537319087242548405128032094158980059487173866717163144634443218651191 + (14555166103125792402328073565938383134169882973774320263087691741333 : Int) * 5) * (224707686595436212742025640160470794900297435869333585815723172216093255955 : Int) = (44941610094917758177367139672461988671975158023281586034745949881677357856 : Int) * 5 * 44941537319087242548405128032094158980059487173866717163144634443218651191 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G036082F00LogY ^ 2) * q11EdgeS003G036082F00LogH3)) = N3.frac (44941610094917758177367139672461988671975158023281586034745949881677357856) (224707686595436212742025640160470794900297435869333585815723172216093255955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (224707686595436212742025640160470794900297435869333585815723172216093255955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (224707686595436212742025640160470794900297435869333585815723172216093255955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44941610094917758177367139672461988671975158023281586034745949881677357856 : Int) * 224707686595436212742025640160470794900297435869333585815723172216093255955 = (44941610094917758177367139672461988671975158023281586034745949881677357856 : Int) * 224707686595436212742025640160470794900297435869333585815723172216093255955 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G036082F00LogY ^ 2) * q11EdgeS003G036082F00LogH3)) = q11EdgeS003G036082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082F00LogY ^ 2) 2 3 q11EdgeS003G036082F00LogH3 q11EdgeS003G036082F00LogH2 q11EdgeS003G036082F00LogH3_exact hBridge32
theorem q11EdgeS003G036082F00LogH1_exact : hsum (q11EdgeS003G036082F00LogY ^ 2) 1 5 = q11EdgeS003G036082F00LogH1 := by
  have hBridge1 : q11EdgeS003G036082F00LogY = N3.frac (-1653025933) (1097858601843) := rfl
  have hInt2 : (1097858601843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1097858601843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1205293509640666802996649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1653025933 : Int) * (-1653025933 : Int) * (1205293509640666802996649 : Int) = (2732494735170520489 : Int) * 1097858601843 * 1097858601843 := rfl
  have hBridge6 : (q11EdgeS003G036082F00LogY * q11EdgeS003G036082F00LogY) = N3.frac (2732494735170520489) (1205293509640666802996649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082F00LogY ^ 2) = (q11EdgeS003G036082F00LogY * q11EdgeS003G036082F00LogY) := pow_two q11EdgeS003G036082F00LogY
  have hBridge8 : (q11EdgeS003G036082F00LogY ^ 2) = N3.frac (2732494735170520489) (1205293509640666802996649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082F00LogH1 = N3.frac (90279694875995751589549031807306286651781091563318180831998533398562456854994174553154839621209849) (270838716219848331421377672947065291354137504846116067493178187070433721771871499187454433364294795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082F00LogH2 = N3.frac (44941610094917758177367139672461988671975158023281586034745949881677357856) (224707686595436212742025640160470794900297435869333585815723172216093255955) := rfl
  have hInt19 : (1205293509640666802996649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (224707686595436212742025640160470794900297435869333585815723172216093255955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (270838716219848331421377672947065291354137504846116067493178187070433721771871499187454433364294795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2732494735170520489 : Int) * (44941610094917758177367139672461988671975158023281586034745949881677357856 : Int) * (270838716219848331421377672947065291354137504846116067493178187070433721771871499187454433364294795 : Int) = (122802712974449089807491617856200401923281279491667605804375084549597703674824003361833111584 : Int) * 1205293509640666802996649 * 224707686595436212742025640160470794900297435869333585815723172216093255955 := rfl
  have hBridge23 : ((q11EdgeS003G036082F00LogY ^ 2) * q11EdgeS003G036082F00LogH2) = N3.frac (122802712974449089807491617856200401923281279491667605804375084549597703674824003361833111584) (270838716219848331421377672947065291354137504846116067493178187070433721771871499187454433364294795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (270838716219848331421377672947065291354137504846116067493178187070433721771871499187454433364294795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (270838716219848331421377672947065291354137504846116067493178187070433721771871499187454433364294795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 270838716219848331421377672947065291354137504846116067493178187070433721771871499187454433364294795 + (122802712974449089807491617856200401923281279491667605804375084549597703674824003361833111584 : Int) * 3) * (270838716219848331421377672947065291354137504846116067493178187070433721771871499187454433364294795 : Int) = (90279694875995751589549031807306286651781091563318180831998533398562456854994174553154839621209849 : Int) * 3 * 270838716219848331421377672947065291354137504846116067493178187070433721771871499187454433364294795 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G036082F00LogY ^ 2) * q11EdgeS003G036082F00LogH2)) = N3.frac (90279694875995751589549031807306286651781091563318180831998533398562456854994174553154839621209849) (270838716219848331421377672947065291354137504846116067493178187070433721771871499187454433364294795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (270838716219848331421377672947065291354137504846116067493178187070433721771871499187454433364294795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (270838716219848331421377672947065291354137504846116067493178187070433721771871499187454433364294795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (90279694875995751589549031807306286651781091563318180831998533398562456854994174553154839621209849 : Int) * 270838716219848331421377672947065291354137504846116067493178187070433721771871499187454433364294795 = (90279694875995751589549031807306286651781091563318180831998533398562456854994174553154839621209849 : Int) * 270838716219848331421377672947065291354137504846116067493178187070433721771871499187454433364294795 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G036082F00LogY ^ 2) * q11EdgeS003G036082F00LogH2)) = q11EdgeS003G036082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082F00LogY ^ 2) 1 4 q11EdgeS003G036082F00LogH2 q11EdgeS003G036082F00LogH1 q11EdgeS003G036082F00LogH2_exact hBridge32
theorem q11EdgeS003G036082F00LogH0_exact : hsum (q11EdgeS003G036082F00LogY ^ 2) 0 6 = q11EdgeS003G036082F00LogH0 := by
  have hBridge1 : q11EdgeS003G036082F00LogY = N3.frac (-1653025933) (1097858601843) := rfl
  have hInt2 : (1097858601843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1097858601843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1205293509640666802996649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1653025933 : Int) * (-1653025933 : Int) * (1205293509640666802996649 : Int) = (2732494735170520489 : Int) * 1097858601843 * 1097858601843 := rfl
  have hBridge6 : (q11EdgeS003G036082F00LogY * q11EdgeS003G036082F00LogY) = N3.frac (2732494735170520489) (1205293509640666802996649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082F00LogY ^ 2) = (q11EdgeS003G036082F00LogY * q11EdgeS003G036082F00LogY) := pow_two q11EdgeS003G036082F00LogY
  have hBridge8 : (q11EdgeS003G036082F00LogY ^ 2) = N3.frac (2732494735170520489) (1205293509640666802996649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082F00LogH0 = N3.frac (326440393507984526734360965975388824876709628397585782226696751350131546500316452340783450198429178594514243426279856238116) (326440146819193585274954148139188464092318626746552940270964043805428849143929764998840988076843536913887775855986633141955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082F00LogH1 = N3.frac (90279694875995751589549031807306286651781091563318180831998533398562456854994174553154839621209849) (270838716219848331421377672947065291354137504846116067493178187070433721771871499187454433364294795) := rfl
  have hInt19 : (1205293509640666802996649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (270838716219848331421377672947065291354137504846116067493178187070433721771871499187454433364294795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (326440146819193585274954148139188464092318626746552940270964043805428849143929764998840988076843536913887775855986633141955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2732494735170520489 : Int) * (90279694875995751589549031807306286651781091563318180831998533398562456854994174553154839621209849 : Int) * (326440146819193585274954148139188464092318626746552940270964043805428849143929764998840988076843536913887775855986633141955 : Int) = (246688790941459406817836200360784391001651032841955732707544702697356386687341942462121585641680626467570293223096161 : Int) * 1205293509640666802996649 * 270838716219848331421377672947065291354137504846116067493178187070433721771871499187454433364294795 := rfl
  have hBridge23 : ((q11EdgeS003G036082F00LogY ^ 2) * q11EdgeS003G036082F00LogH1) = N3.frac (246688790941459406817836200360784391001651032841955732707544702697356386687341942462121585641680626467570293223096161) (326440146819193585274954148139188464092318626746552940270964043805428849143929764998840988076843536913887775855986633141955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (326440146819193585274954148139188464092318626746552940270964043805428849143929764998840988076843536913887775855986633141955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (326440146819193585274954148139188464092318626746552940270964043805428849143929764998840988076843536913887775855986633141955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 326440146819193585274954148139188464092318626746552940270964043805428849143929764998840988076843536913887775855986633141955 + (246688790941459406817836200360784391001651032841955732707544702697356386687341942462121585641680626467570293223096161 : Int) * 1) * (326440146819193585274954148139188464092318626746552940270964043805428849143929764998840988076843536913887775855986633141955 : Int) = (326440393507984526734360965975388824876709628397585782226696751350131546500316452340783450198429178594514243426279856238116 : Int) * 1 * 326440146819193585274954148139188464092318626746552940270964043805428849143929764998840988076843536913887775855986633141955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G036082F00LogY ^ 2) * q11EdgeS003G036082F00LogH1)) = N3.frac (326440393507984526734360965975388824876709628397585782226696751350131546500316452340783450198429178594514243426279856238116) (326440146819193585274954148139188464092318626746552940270964043805428849143929764998840988076843536913887775855986633141955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (326440146819193585274954148139188464092318626746552940270964043805428849143929764998840988076843536913887775855986633141955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (326440146819193585274954148139188464092318626746552940270964043805428849143929764998840988076843536913887775855986633141955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (326440393507984526734360965975388824876709628397585782226696751350131546500316452340783450198429178594514243426279856238116 : Int) * 326440146819193585274954148139188464092318626746552940270964043805428849143929764998840988076843536913887775855986633141955 = (326440393507984526734360965975388824876709628397585782226696751350131546500316452340783450198429178594514243426279856238116 : Int) * 326440146819193585274954148139188464092318626746552940270964043805428849143929764998840988076843536913887775855986633141955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G036082F00LogY ^ 2) * q11EdgeS003G036082F00LogH1)) = q11EdgeS003G036082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082F00LogY ^ 2) 0 5 q11EdgeS003G036082F00LogH1 q11EdgeS003G036082F00LogH0 q11EdgeS003G036082F00LogH1_exact hBridge32
theorem q11EdgeS003G036082F00LogP0_exact : (q11EdgeS003G036082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G036082F00LogP0 := by
  have hBridge1 : q11EdgeS003G036082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G036082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G036082F00LogP1_exact : (q11EdgeS003G036082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G036082F00LogP1 := by
  have hBridge1 : q11EdgeS003G036082F00LogP1 = N3.frac (2732494735170520489) (1205293509640666802996649) := rfl
  have hBridge2 : q11EdgeS003G036082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G036082F00LogY = N3.frac (-1653025933) (1097858601843) := rfl
  have hInt4 : (1097858601843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1097858601843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1205293509640666802996649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1653025933 : Int) * (-1653025933 : Int) * (1205293509640666802996649 : Int) = (2732494735170520489 : Int) * 1097858601843 * 1097858601843 := rfl
  have hBridge8 : (q11EdgeS003G036082F00LogY * q11EdgeS003G036082F00LogY) = N3.frac (2732494735170520489) (1205293509640666802996649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082F00LogY ^ 2) = (q11EdgeS003G036082F00LogY * q11EdgeS003G036082F00LogY) := pow_two q11EdgeS003G036082F00LogY
  have hBridge10 : (q11EdgeS003G036082F00LogY ^ 2) = N3.frac (2732494735170520489) (1205293509640666802996649) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1205293509640666802996649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1205293509640666802996649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2732494735170520489 : Int) * (1205293509640666802996649 : Int) = (2732494735170520489 : Int) * 1 * 1205293509640666802996649 := rfl
  have hBridge15 : (q11EdgeS003G036082F00LogP0 * (q11EdgeS003G036082F00LogY ^ 2)) = N3.frac (2732494735170520489) (1205293509640666802996649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1205293509640666802996649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1205293509640666802996649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2732494735170520489 : Int) * 1205293509640666802996649 = (2732494735170520489 : Int) * 1205293509640666802996649 := rfl
  have hBridge19 : (q11EdgeS003G036082F00LogP0 * (q11EdgeS003G036082F00LogY ^ 2)) = q11EdgeS003G036082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082F00LogY ^ 2) 0 q11EdgeS003G036082F00LogP0 q11EdgeS003G036082F00LogP1 q11EdgeS003G036082F00LogP0_exact hBridge19
theorem q11EdgeS003G036082F00LogP2_exact : (q11EdgeS003G036082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G036082F00LogP2 := by
  have hBridge1 : q11EdgeS003G036082F00LogP2 = N3.frac (7466527477734612901833328067168799121) (1452732444381916159577739529364629060086305229201) := rfl
  have hBridge2 : q11EdgeS003G036082F00LogP1 = N3.frac (2732494735170520489) (1205293509640666802996649) := rfl
  have hBridge3 : q11EdgeS003G036082F00LogY = N3.frac (-1653025933) (1097858601843) := rfl
  have hInt4 : (1097858601843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1097858601843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1205293509640666802996649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1653025933 : Int) * (-1653025933 : Int) * (1205293509640666802996649 : Int) = (2732494735170520489 : Int) * 1097858601843 * 1097858601843 := rfl
  have hBridge8 : (q11EdgeS003G036082F00LogY * q11EdgeS003G036082F00LogY) = N3.frac (2732494735170520489) (1205293509640666802996649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082F00LogY ^ 2) = (q11EdgeS003G036082F00LogY * q11EdgeS003G036082F00LogY) := pow_two q11EdgeS003G036082F00LogY
  have hBridge10 : (q11EdgeS003G036082F00LogY ^ 2) = N3.frac (2732494735170520489) (1205293509640666802996649) := hBridge9.trans hBridge8
  have hInt11 : (1205293509640666802996649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1205293509640666802996649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1452732444381916159577739529364629060086305229201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2732494735170520489 : Int) * (2732494735170520489 : Int) * (1452732444381916159577739529364629060086305229201 : Int) = (7466527477734612901833328067168799121 : Int) * 1205293509640666802996649 * 1205293509640666802996649 := rfl
  have hBridge15 : (q11EdgeS003G036082F00LogP1 * (q11EdgeS003G036082F00LogY ^ 2)) = N3.frac (7466527477734612901833328067168799121) (1452732444381916159577739529364629060086305229201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1452732444381916159577739529364629060086305229201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1452732444381916159577739529364629060086305229201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7466527477734612901833328067168799121 : Int) * 1452732444381916159577739529364629060086305229201 = (7466527477734612901833328067168799121 : Int) * 1452732444381916159577739529364629060086305229201 := rfl
  have hBridge19 : (q11EdgeS003G036082F00LogP1 * (q11EdgeS003G036082F00LogY ^ 2)) = q11EdgeS003G036082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082F00LogY ^ 2) 1 q11EdgeS003G036082F00LogP1 q11EdgeS003G036082F00LogP2 q11EdgeS003G036082F00LogP1_exact hBridge19
theorem q11EdgeS003G036082F00LogP3_exact : (q11EdgeS003G036082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G036082F00LogP3 := by
  have hBridge1 : q11EdgeS003G036082F00LogP3 = N3.frac (20402247022915855398157883595312798052916176406655690169) (1750968986457944514872927066185486713508811188592209759603037705579947449) := rfl
  have hBridge2 : q11EdgeS003G036082F00LogP2 = N3.frac (7466527477734612901833328067168799121) (1452732444381916159577739529364629060086305229201) := rfl
  have hBridge3 : q11EdgeS003G036082F00LogY = N3.frac (-1653025933) (1097858601843) := rfl
  have hInt4 : (1097858601843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1097858601843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1205293509640666802996649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1653025933 : Int) * (-1653025933 : Int) * (1205293509640666802996649 : Int) = (2732494735170520489 : Int) * 1097858601843 * 1097858601843 := rfl
  have hBridge8 : (q11EdgeS003G036082F00LogY * q11EdgeS003G036082F00LogY) = N3.frac (2732494735170520489) (1205293509640666802996649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082F00LogY ^ 2) = (q11EdgeS003G036082F00LogY * q11EdgeS003G036082F00LogY) := pow_two q11EdgeS003G036082F00LogY
  have hBridge10 : (q11EdgeS003G036082F00LogY ^ 2) = N3.frac (2732494735170520489) (1205293509640666802996649) := hBridge9.trans hBridge8
  have hInt11 : (1452732444381916159577739529364629060086305229201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1205293509640666802996649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1750968986457944514872927066185486713508811188592209759603037705579947449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7466527477734612901833328067168799121 : Int) * (2732494735170520489 : Int) * (1750968986457944514872927066185486713508811188592209759603037705579947449 : Int) = (20402247022915855398157883595312798052916176406655690169 : Int) * 1452732444381916159577739529364629060086305229201 * 1205293509640666802996649 := rfl
  have hBridge15 : (q11EdgeS003G036082F00LogP2 * (q11EdgeS003G036082F00LogY ^ 2)) = N3.frac (20402247022915855398157883595312798052916176406655690169) (1750968986457944514872927066185486713508811188592209759603037705579947449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1750968986457944514872927066185486713508811188592209759603037705579947449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1750968986457944514872927066185486713508811188592209759603037705579947449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20402247022915855398157883595312798052916176406655690169 : Int) * 1750968986457944514872927066185486713508811188592209759603037705579947449 = (20402247022915855398157883595312798052916176406655690169 : Int) * 1750968986457944514872927066185486713508811188592209759603037705579947449 := rfl
  have hBridge19 : (q11EdgeS003G036082F00LogP2 * (q11EdgeS003G036082F00LogY ^ 2)) = q11EdgeS003G036082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082F00LogY ^ 2) 2 q11EdgeS003G036082F00LogP2 q11EdgeS003G036082F00LogP3 q11EdgeS003G036082F00LogP2_exact hBridge19
theorem q11EdgeS003G036082F00LogP4_exact : (q11EdgeS003G036082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G036082F00LogP4 := by
  have hBridge1 : q11EdgeS003G036082F00LogP4 = N3.frac (55749032575766000362534151491282263367589519859459406621456951357250372641) (2110431554959857127958787061925184088473798739060644681765024834315067961858738954707437143098401) := rfl
  have hBridge2 : q11EdgeS003G036082F00LogP3 = N3.frac (20402247022915855398157883595312798052916176406655690169) (1750968986457944514872927066185486713508811188592209759603037705579947449) := rfl
  have hBridge3 : q11EdgeS003G036082F00LogY = N3.frac (-1653025933) (1097858601843) := rfl
  have hInt4 : (1097858601843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1097858601843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1205293509640666802996649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1653025933 : Int) * (-1653025933 : Int) * (1205293509640666802996649 : Int) = (2732494735170520489 : Int) * 1097858601843 * 1097858601843 := rfl
  have hBridge8 : (q11EdgeS003G036082F00LogY * q11EdgeS003G036082F00LogY) = N3.frac (2732494735170520489) (1205293509640666802996649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082F00LogY ^ 2) = (q11EdgeS003G036082F00LogY * q11EdgeS003G036082F00LogY) := pow_two q11EdgeS003G036082F00LogY
  have hBridge10 : (q11EdgeS003G036082F00LogY ^ 2) = N3.frac (2732494735170520489) (1205293509640666802996649) := hBridge9.trans hBridge8
  have hInt11 : (1750968986457944514872927066185486713508811188592209759603037705579947449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1205293509640666802996649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2110431554959857127958787061925184088473798739060644681765024834315067961858738954707437143098401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20402247022915855398157883595312798052916176406655690169 : Int) * (2732494735170520489 : Int) * (2110431554959857127958787061925184088473798739060644681765024834315067961858738954707437143098401 : Int) = (55749032575766000362534151491282263367589519859459406621456951357250372641 : Int) * 1750968986457944514872927066185486713508811188592209759603037705579947449 * 1205293509640666802996649 := rfl
  have hBridge15 : (q11EdgeS003G036082F00LogP3 * (q11EdgeS003G036082F00LogY ^ 2)) = N3.frac (55749032575766000362534151491282263367589519859459406621456951357250372641) (2110431554959857127958787061925184088473798739060644681765024834315067961858738954707437143098401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2110431554959857127958787061925184088473798739060644681765024834315067961858738954707437143098401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2110431554959857127958787061925184088473798739060644681765024834315067961858738954707437143098401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (55749032575766000362534151491282263367589519859459406621456951357250372641 : Int) * 2110431554959857127958787061925184088473798739060644681765024834315067961858738954707437143098401 = (55749032575766000362534151491282263367589519859459406621456951357250372641 : Int) * 2110431554959857127958787061925184088473798739060644681765024834315067961858738954707437143098401 := rfl
  have hBridge19 : (q11EdgeS003G036082F00LogP3 * (q11EdgeS003G036082F00LogY ^ 2)) = q11EdgeS003G036082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082F00LogY ^ 2) 3 q11EdgeS003G036082F00LogP3 q11EdgeS003G036082F00LogP4 q11EdgeS003G036082F00LogP3_exact hBridge19
theorem q11EdgeS003G036082F00LogP5_exact : (q11EdgeS003G036082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G036082F00LogP5 := by
  have hBridge1 : q11EdgeS003G036082F00LogP5 = N3.frac (152333938004130436878729208139014683842315263443618920217065486905578424556208092373175541449) (2543689455733975989155486868617052966953132156466646287825693847834510512809842324666293413585793794134190461215480258249) := rfl
  have hBridge2 : q11EdgeS003G036082F00LogP4 = N3.frac (55749032575766000362534151491282263367589519859459406621456951357250372641) (2110431554959857127958787061925184088473798739060644681765024834315067961858738954707437143098401) := rfl
  have hBridge3 : q11EdgeS003G036082F00LogY = N3.frac (-1653025933) (1097858601843) := rfl
  have hInt4 : (1097858601843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1097858601843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1205293509640666802996649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1653025933 : Int) * (-1653025933 : Int) * (1205293509640666802996649 : Int) = (2732494735170520489 : Int) * 1097858601843 * 1097858601843 := rfl
  have hBridge8 : (q11EdgeS003G036082F00LogY * q11EdgeS003G036082F00LogY) = N3.frac (2732494735170520489) (1205293509640666802996649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082F00LogY ^ 2) = (q11EdgeS003G036082F00LogY * q11EdgeS003G036082F00LogY) := pow_two q11EdgeS003G036082F00LogY
  have hBridge10 : (q11EdgeS003G036082F00LogY ^ 2) = N3.frac (2732494735170520489) (1205293509640666802996649) := hBridge9.trans hBridge8
  have hInt11 : (2110431554959857127958787061925184088473798739060644681765024834315067961858738954707437143098401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1205293509640666802996649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2543689455733975989155486868617052966953132156466646287825693847834510512809842324666293413585793794134190461215480258249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (55749032575766000362534151491282263367589519859459406621456951357250372641 : Int) * (2732494735170520489 : Int) * (2543689455733975989155486868617052966953132156466646287825693847834510512809842324666293413585793794134190461215480258249 : Int) = (152333938004130436878729208139014683842315263443618920217065486905578424556208092373175541449 : Int) * 2110431554959857127958787061925184088473798739060644681765024834315067961858738954707437143098401 * 1205293509640666802996649 := rfl
  have hBridge15 : (q11EdgeS003G036082F00LogP4 * (q11EdgeS003G036082F00LogY ^ 2)) = N3.frac (152333938004130436878729208139014683842315263443618920217065486905578424556208092373175541449) (2543689455733975989155486868617052966953132156466646287825693847834510512809842324666293413585793794134190461215480258249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2543689455733975989155486868617052966953132156466646287825693847834510512809842324666293413585793794134190461215480258249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2543689455733975989155486868617052966953132156466646287825693847834510512809842324666293413585793794134190461215480258249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (152333938004130436878729208139014683842315263443618920217065486905578424556208092373175541449 : Int) * 2543689455733975989155486868617052966953132156466646287825693847834510512809842324666293413585793794134190461215480258249 = (152333938004130436878729208139014683842315263443618920217065486905578424556208092373175541449 : Int) * 2543689455733975989155486868617052966953132156466646287825693847834510512809842324666293413585793794134190461215480258249 := rfl
  have hBridge19 : (q11EdgeS003G036082F00LogP4 * (q11EdgeS003G036082F00LogY ^ 2)) = q11EdgeS003G036082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082F00LogY ^ 2) 4 q11EdgeS003G036082F00LogP4 q11EdgeS003G036082F00LogP5 q11EdgeS003G036082F00LogP4_exact hBridge19
theorem q11EdgeS003G036082F00LogP6_exact : (q11EdgeS003G036082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G036082F00LogP6 := by
  have hBridge1 : q11EdgeS003G036082F00LogP6 = N3.frac (416251683584078884624137400846921309957263591436798666454086222324770480201595653757270034137397834825723248561) (3065892391537561481912335226563713636263510014531213230742976625712954594320364728461432826834026136194432564949000566361036964667468133601607601) := rfl
  have hBridge2 : q11EdgeS003G036082F00LogP5 = N3.frac (152333938004130436878729208139014683842315263443618920217065486905578424556208092373175541449) (2543689455733975989155486868617052966953132156466646287825693847834510512809842324666293413585793794134190461215480258249) := rfl
  have hBridge3 : q11EdgeS003G036082F00LogY = N3.frac (-1653025933) (1097858601843) := rfl
  have hInt4 : (1097858601843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1097858601843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1205293509640666802996649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1653025933 : Int) * (-1653025933 : Int) * (1205293509640666802996649 : Int) = (2732494735170520489 : Int) * 1097858601843 * 1097858601843 := rfl
  have hBridge8 : (q11EdgeS003G036082F00LogY * q11EdgeS003G036082F00LogY) = N3.frac (2732494735170520489) (1205293509640666802996649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082F00LogY ^ 2) = (q11EdgeS003G036082F00LogY * q11EdgeS003G036082F00LogY) := pow_two q11EdgeS003G036082F00LogY
  have hBridge10 : (q11EdgeS003G036082F00LogY ^ 2) = N3.frac (2732494735170520489) (1205293509640666802996649) := hBridge9.trans hBridge8
  have hInt11 : (2543689455733975989155486868617052966953132156466646287825693847834510512809842324666293413585793794134190461215480258249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1205293509640666802996649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3065892391537561481912335226563713636263510014531213230742976625712954594320364728461432826834026136194432564949000566361036964667468133601607601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (152333938004130436878729208139014683842315263443618920217065486905578424556208092373175541449 : Int) * (2732494735170520489 : Int) * (3065892391537561481912335226563713636263510014531213230742976625712954594320364728461432826834026136194432564949000566361036964667468133601607601 : Int) = (416251683584078884624137400846921309957263591436798666454086222324770480201595653757270034137397834825723248561 : Int) * 2543689455733975989155486868617052966953132156466646287825693847834510512809842324666293413585793794134190461215480258249 * 1205293509640666802996649 := rfl
  have hBridge15 : (q11EdgeS003G036082F00LogP5 * (q11EdgeS003G036082F00LogY ^ 2)) = N3.frac (416251683584078884624137400846921309957263591436798666454086222324770480201595653757270034137397834825723248561) (3065892391537561481912335226563713636263510014531213230742976625712954594320364728461432826834026136194432564949000566361036964667468133601607601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3065892391537561481912335226563713636263510014531213230742976625712954594320364728461432826834026136194432564949000566361036964667468133601607601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3065892391537561481912335226563713636263510014531213230742976625712954594320364728461432826834026136194432564949000566361036964667468133601607601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (416251683584078884624137400846921309957263591436798666454086222324770480201595653757270034137397834825723248561 : Int) * 3065892391537561481912335226563713636263510014531213230742976625712954594320364728461432826834026136194432564949000566361036964667468133601607601 = (416251683584078884624137400846921309957263591436798666454086222324770480201595653757270034137397834825723248561 : Int) * 3065892391537561481912335226563713636263510014531213230742976625712954594320364728461432826834026136194432564949000566361036964667468133601607601 := rfl
  have hBridge19 : (q11EdgeS003G036082F00LogP5 * (q11EdgeS003G036082F00LogY ^ 2)) = q11EdgeS003G036082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082F00LogY ^ 2) 5 q11EdgeS003G036082F00LogP5 q11EdgeS003G036082F00LogP6 q11EdgeS003G036082F00LogP5_exact hBridge19
def q11EdgeS003G036082F00LogPositive : QI := ⟨((1141529561063 : Rat) / 549755813888), ((142691195133 : Rat) / 68719476736)⟩
theorem q11EdgeS003G036082F00LogPositive_exact : logPos q11EdgeS003G036082F00LogArgument q11EdgeS003G036082F00LogK = q11EdgeS003G036082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G036082F00LogArgument q11EdgeS003G036082F00LogK q11EdgeS003G036082F00LogDown q11EdgeS003G036082F00LogUp q11EdgeS003G036082F00LogY q11EdgeS003G036082F00LogH0 q11EdgeS003G036082F00LogP6 q11EdgeS003G036082F00LogPositive
    q11EdgeS003G036082F00LogDown_exact q11EdgeS003G036082F00LogUp_exact q11EdgeS003G036082F00LogY_exact q11EdgeS003G036082F00LogH0_exact q11EdgeS003G036082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082F00LogDown = N3.frac (548102787955) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G036082F00LogUp = N3.frac (1096205575911) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G036082F00LogY = N3.frac (-1653025933) (1097858601843) := rfl
  have hBridge7 : q11EdgeS003G036082F00LogH0 = N3.frac (326440393507984526734360965975388824876709628397585782226696751350131546500316452340783450198429178594514243426279856238116) (326440146819193585274954148139188464092318626746552940270964043805428849143929764998840988076843536913887775855986633141955) := rfl
  have hBridge8 : q11EdgeS003G036082F00LogP6 = N3.frac (416251683584078884624137400846921309957263591436798666454086222324770480201595653757270034137397834825723248561) (3065892391537561481912335226563713636263510014531213230742976625712954594320364728461432826834026136194432564949000566361036964667468133601607601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (548102787955 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 548102787954 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G036082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1097858601843 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1097858601842 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-1653025933 : Int) * 1 < (0 : Int) * 1097858601843 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1653025932 rfl
  have hBridge16 : q11EdgeS003G036082F00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G036082F00LogY) = N3.frac (1653025933) (1097858601843) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-1653025933) (1097858601843))
  have hInt18 : (1097858601843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (326440146819193585274954148139188464092318626746552940270964043805428849143929764998840988076843536913887775855986633141955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (358385123172343513246715553802022547345067537636036394925661274701953521454171299272219125685524078880951792690662457582523682443623065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-1653025933 : Int) * (326440393507984526734360965975388824876709628397585782226696751350131546500316452340783450198429178594514243426279856238116 : Int) * (358385123172343513246715553802022547345067537636036394925661274701953521454171299272219125685524078880951792690662457582523682443623065 : Int) = (-539614436047423265254630478940248367279596543452002532612820214908620209326418488425873596715217428080620535921515376077117571062228 : Int) * 1097858601843 * 326440146819193585274954148139188464092318626746552940270964043805428849143929764998840988076843536913887775855986633141955 := rfl
  have hBridge22 : (q11EdgeS003G036082F00LogY * q11EdgeS003G036082F00LogH0) = N3.frac (-539614436047423265254630478940248367279596543452002532612820214908620209326418488425873596715217428080620535921515376077117571062228) (358385123172343513246715553802022547345067537636036394925661274701953521454171299272219125685524078880951792690662457582523682443623065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (358385123172343513246715553802022547345067537636036394925661274701953521454171299272219125685524078880951792690662457582523682443623065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (358385123172343513246715553802022547345067537636036394925661274701953521454171299272219125685524078880951792690662457582523682443623065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-539614436047423265254630478940248367279596543452002532612820214908620209326418488425873596715217428080620535921515376077117571062228 : Int) * (358385123172343513246715553802022547345067537636036394925661274701953521454171299272219125685524078880951792690662457582523682443623065 : Int) = (-1079228872094846530509260957880496734559193086904005065225640429817240418652836976851747193430434856161241071843030752154235142124456 : Int) * 1 * 358385123172343513246715553802022547345067537636036394925661274701953521454171299272219125685524078880951792690662457582523682443623065 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G036082F00LogY * q11EdgeS003G036082F00LogH0)) = N3.frac (-1079228872094846530509260957880496734559193086904005065225640429817240418652836976851747193430434856161241071843030752154235142124456) (358385123172343513246715553802022547345067537636036394925661274701953521454171299272219125685524078880951792690662457582523682443623065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1097858601843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3065892391537561481912335226563713636263510014531213230742976625712954594320364728461432826834026136194432564949000566361036964667468133601607601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3365916334374518773549927485730355286066090567272866370585987262397254253973098889610480991816467066100939232555658050385343180381467156582617648810981408643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1653025933 : Int) * (416251683584078884624137400846921309957263591436798666454086222324770480201595653757270034137397834825723248561 : Int) * (3365916334374518773549927485730355286066090567272866370585987262397254253973098889610480991816467066100939232555658050385343180381467156582617648810981408643 : Int) = (688074827619392782201414081355177088569687838361744926148421679320849152046100683640856253712913906104971065352337932413 : Int) * 1097858601843 * 3065892391537561481912335226563713636263510014531213230742976625712954594320364728461432826834026136194432564949000566361036964667468133601607601 := rfl
  have hBridge32 : ((-q11EdgeS003G036082F00LogY) * q11EdgeS003G036082F00LogP6) = N3.frac (688074827619392782201414081355177088569687838361744926148421679320849152046100683640856253712913906104971065352337932413) (3365916334374518773549927485730355286066090567272866370585987262397254253973098889610480991816467066100939232555658050385343180381467156582617648810981408643) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1097858601843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1097858601843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1205293509640666802996649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-1653025933 : Int) * (-1653025933 : Int) * (1205293509640666802996649 : Int) = (2732494735170520489 : Int) * 1097858601843 * 1097858601843 := rfl
  have hBridge37 : (q11EdgeS003G036082F00LogY * q11EdgeS003G036082F00LogY) = N3.frac (2732494735170520489) (1205293509640666802996649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G036082F00LogY ^ 2) = (q11EdgeS003G036082F00LogY * q11EdgeS003G036082F00LogY) := pow_two q11EdgeS003G036082F00LogY
  have hBridge39 : (q11EdgeS003G036082F00LogY ^ 2) = N3.frac (2732494735170520489) (1205293509640666802996649) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1205293509640666802996649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1205293509640666802996649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1205293509640666802996649 - (2732494735170520489 : Int) * 1) * (1205293509640666802996649 : Int) = (1205290777145931632476160 : Int) * 1 * 1205293509640666802996649 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G036082F00LogY ^ 2)) = N3.frac (1205290777145931632476160) (1205293509640666802996649) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3365916334374518773549927485730355286066090567272866370585987262397254253973098889610480991816467066100939232555658050385343180381467156582617648810981408643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1205293509640666802996649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3365908703578709174585091030720584157932920308218564249622114598971439181264755003067134630112256076527219609385594662584396571717740214304781637667384197120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1205290777145931632476160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (688074827619392782201414081355177088569687838361744926148421679320849152046100683640856253712913906104971065352337932413 : Int) * 1205293509640666802996649 * (3365908703578709174585091030720584157932920308218564249622114598971439181264755003067134630112256076527219609385594662584396571717740214304781637667384197120 : Int) = (688074827619392782201414081355177088569687838361744926148421679320849152046100683640856253712913906104971065352337932413 : Int) * 3365916334374518773549927485730355286066090567272866370585987262397254253973098889610480991816467066100939232555658050385343180381467156582617648810981408643 * (1205290777145931632476160 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G036082F00LogY) * q11EdgeS003G036082F00LogP6) / ((1 : Rat) - (q11EdgeS003G036082F00LogY ^ 2))) = N3.frac (688074827619392782201414081355177088569687838361744926148421679320849152046100683640856253712913906104971065352337932413) (3365908703578709174585091030720584157932920308218564249622114598971439181264755003067134630112256076527219609385594662584396571717740214304781637667384197120) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3365908703578709174585091030720584157932920308218564249622114598971439181264755003067134630112256076527219609385594662584396571717740214304781637667384197120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1682954351789354587292545515360292078966460154109282124811057299485719590632377501533567315056128038263609804692797331292198285858870107152390818833692098560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (688074827619392782201414081355177088569687838361744926148421679320849152046100683640856253712913906104971065352337932413 : Int) * (1682954351789354587292545515360292078966460154109282124811057299485719590632377501533567315056128038263609804692797331292198285858870107152390818833692098560 : Int) = (688074827619392782201414081355177088569687838361744926148421679320849152046100683640856253712913906104971065352337932413 : Int) * 1 * 3365908703578709174585091030720584157932920308218564249622114598971439181264755003067134630112256076527219609385594662584396571717740214304781637667384197120 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G036082F00LogY) * q11EdgeS003G036082F00LogP6) / ((1 : Rat) - (q11EdgeS003G036082F00LogY ^ 2)))) = N3.frac (688074827619392782201414081355177088569687838361744926148421679320849152046100683640856253712913906104971065352337932413) (1682954351789354587292545515360292078966460154109282124811057299485719590632377501533567315056128038263609804692797331292198285858870107152390818833692098560) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS003G036082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G036082F00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G036082F00LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G036082F00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1096205575911 : Int) * 549755813888 - (548102787955 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G036082F00LogUp - q11EdgeS003G036082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1096205575910 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (548102787955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1096205575910 : Int) = (1 : Int) * 1099511627776 * (548102787955 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G036082F00LogUp - q11EdgeS003G036082F00LogDown) / q11EdgeS003G036082F00LogDown) = N3.frac (1) (1096205575910) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (358385123172343513246715553802022547345067537636036394925661274701953521454171299272219125685524078880951792690662457582523682443623065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1682954351789354587292545515360292078966460154109282124811057299485719590632377501533567315056128038263609804692797331292198285858870107152390818833692098560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (129587485087780303221526004682742490080417431866414723610451412060400408478693067618084683259321858946297954961345394509499268011132998250734093050194291589120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1079228872094846530509260957880496734559193086904005065225640429817240418652836976851747193430434856161241071843030752154235142124456 : Int) * 1682954351789354587292545515360292078966460154109282124811057299485719590632377501533567315056128038263609804692797331292198285858870107152390818833692098560 - (688074827619392782201414081355177088569687838361744926148421679320849152046100683640856253712913906104971065352337932413 : Int) * 358385123172343513246715553802022547345067537636036394925661274701953521454171299272219125685524078880951792690662457582523682443623065) * (129587485087780303221526004682742490080417431866414723610451412060400408478693067618084683259321858946297954961345394509499268011132998250734093050194291589120 : Int) = (-390235381789657447072040153502895417684007657300292618223026014571203083932004196707196011763967708140459648375491755296359067658987842849785957069872686489 : Int) * 358385123172343513246715553802022547345067537636036394925661274701953521454171299272219125685524078880951792690662457582523682443623065 * 1682954351789354587292545515360292078966460154109282124811057299485719590632377501533567315056128038263609804692797331292198285858870107152390818833692098560 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G036082F00LogY * q11EdgeS003G036082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS003G036082F00LogY) * q11EdgeS003G036082F00LogP6) / ((1 : Rat) - (q11EdgeS003G036082F00LogY ^ 2))))) = N3.frac (-390235381789657447072040153502895417684007657300292618223026014571203083932004196707196011763967708140459648375491755296359067658987842849785957069872686489) (129587485087780303221526004682742490080417431866414723610451412060400408478693067618084683259321858946297954961345394509499268011132998250734093050194291589120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G036082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (129587485087780303221526004682742490080417431866414723610451412060400408478693067618084683259321858946297954961345394509499268011132998250734093050194291589120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (12358425625589399644997215717577218063394301592484924660725728231468239639157587777908771825725732702855868812689341975164343644250202012132081322688512000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-390235381789657447072040153502895417684007657300292618223026014571203083932004196707196011763967708140459648375491755296359067658987842849785957069872686489 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 129587485087780303221526004682742490080417431866414723610451412060400408478693067618084683259321858946297954961345394509499268011132998250734093050194291589120) * (12358425625589399644997215717577218063394301592484924660725728231468239639157587777908771825725732702855868812689341975164343644250202012132081322688512000000000000000000000 : Int) = (25661407889514633633395099835711740621523289135978640634713053039834847378086755959883870085998200556989707201683476429744622711560502328983369192549524951548144892912936887 : Int) * 129587485087780303221526004682742490080417431866414723610451412060400408478693067618084683259321858946297954961345394509499268011132998250734093050194291589120 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G036082F00LogY * q11EdgeS003G036082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS003G036082F00LogY) * q11EdgeS003G036082F00LogP6) / ((1 : Rat) - (q11EdgeS003G036082F00LogY ^ 2))))) + ((q11EdgeS003G036082F00LogK : Rat) * L2.lo)) = N3.frac (25661407889514633633395099835711740621523289135978640634713053039834847378086755959883870085998200556989707201683476429744622711560502328983369192549524951548144892912936887) (12358425625589399644997215717577218063394301592484924660725728231468239639157587777908771825725732702855868812689341975164343644250202012132081322688512000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (358385123172343513246715553802022547345067537636036394925661274701953521454171299272219125685524078880951792690662457582523682443623065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1682954351789354587292545515360292078966460154109282124811057299485719590632377501533567315056128038263609804692797331292198285858870107152390818833692098560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (129587485087780303221526004682742490080417431866414723610451412060400408478693067618084683259321858946297954961345394509499268011132998250734093050194291589120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1079228872094846530509260957880496734559193086904005065225640429817240418652836976851747193430434856161241071843030752154235142124456 : Int) * 1682954351789354587292545515360292078966460154109282124811057299485719590632377501533567315056128038263609804692797331292198285858870107152390818833692098560 + (688074827619392782201414081355177088569687838361744926148421679320849152046100683640856253712913906104971065352337932413 : Int) * 358385123172343513246715553802022547345067537636036394925661274701953521454171299272219125685524078880951792690662457582523682443623065) * (129587485087780303221526004682742490080417431866414723610451412060400408478693067618084683259321858946297954961345394509499268011132998250734093050194291589120 : Int) = (-390235381789657447072040153502895311720484203913804159205257485873931444200077088998477384907029092729690233275986474604495995870246302684241892809831094887 : Int) * 358385123172343513246715553802022547345067537636036394925661274701953521454171299272219125685524078880951792690662457582523682443623065 * 1682954351789354587292545515360292078966460154109282124811057299485719590632377501533567315056128038263609804692797331292198285858870107152390818833692098560 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G036082F00LogY * q11EdgeS003G036082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS003G036082F00LogY) * q11EdgeS003G036082F00LogP6) / ((1 : Rat) - (q11EdgeS003G036082F00LogY ^ 2))))) = N3.frac (-390235381789657447072040153502895311720484203913804159205257485873931444200077088998477384907029092729690233275986474604495995870246302684241892809831094887) (129587485087780303221526004682742490080417431866414723610451412060400408478693067618084683259321858946297954961345394509499268011132998250734093050194291589120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (129587485087780303221526004682742490080417431866414723610451412060400408478693067618084683259321858946297954961345394509499268011132998250734093050194291589120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1096205575910 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (25917497017556060644305200936548498016083486373282944722090282412080081695738613523616936651864371789259590992269078901899853602226599650146818610038858317824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-390235381789657447072040153502895311720484203913804159205257485873931444200077088998477384907029092729690233275986474604495995870246302684241892809831094887 : Int) * 1096205575910 + (1 : Int) * 129587485087780303221526004682742490080417431866414723610451412060400408478693067618084683259321858946297954961345394509499268011132998250734093050194291589120) * (25917497017556060644305200936548498016083486373282944722090282412080081695738613523616936651864371789259590992269078901899853602226599650146818610038858317824 : Int) = (-78047076334288572805412490306507212109305693782415077712800225997496731960370297462425203550529508844843039944194995114809464519709270460828915989018523771 : Int) * 129587485087780303221526004682742490080417431866414723610451412060400408478693067618084683259321858946297954961345394509499268011132998250734093050194291589120 * 1096205575910 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G036082F00LogY * q11EdgeS003G036082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS003G036082F00LogY) * q11EdgeS003G036082F00LogP6) / ((1 : Rat) - (q11EdgeS003G036082F00LogY ^ 2))))) + ((q11EdgeS003G036082F00LogUp - q11EdgeS003G036082F00LogDown) / q11EdgeS003G036082F00LogDown)) = N3.frac (-78047076334288572805412490306507212109305693782415077712800225997496731960370297462425203550529508844843039944194995114809464519709270460828915989018523771) (25917497017556060644305200936548498016083486373282944722090282412080081695738613523616936651864371789259590992269078901899853602226599650146818610038858317824) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G036082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (25917497017556060644305200936548498016083486373282944722090282412080081695738613523616936651864371789259590992269078901899853602226599650146818610038858317824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (12358425625589399644997215717577218063394301592484924660725728231468239639157587777908771825725732702855868812689341975164343644250202012132081322688512000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-78047076334288572805412490306507212109305693782415077712800225997496731960370297462425203550529508844843039944194995114809464519709270460828915989018523771 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 25917497017556060644305200936548498016083486373282944722090282412080081695738613523616936651864371789259590992269078901899853602226599650146818610038858317824) * (12358425625589399644997215717577218063394301592484924660725728231468239639157587777908771825725732702855868812689341975164343644250202012132081322688512000000000000000000000 : Int) = (25661407889525907454599642010740894470820055150310119201826955816570435794659470474194351273765935024188126629405690399600999894515717561267356159746769506295364195963033673 : Int) * 25917497017556060644305200936548498016083486373282944722090282412080081695738613523616936651864371789259590992269078901899853602226599650146818610038858317824 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G036082F00LogY * q11EdgeS003G036082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS003G036082F00LogY) * q11EdgeS003G036082F00LogP6) / ((1 : Rat) - (q11EdgeS003G036082F00LogY ^ 2))))) + ((q11EdgeS003G036082F00LogUp - q11EdgeS003G036082F00LogDown) / q11EdgeS003G036082F00LogDown)) + ((q11EdgeS003G036082F00LogK : Rat) * L2.hi)) = N3.frac (25661407889525907454599642010740894470820055150310119201826955816570435794659470474194351273765935024188126629405690399600999894515717561267356159746769506295364195963033673) (12358425625589399644997215717577218063394301592484924660725728231468239639157587777908771825725732702855868812689341975164343644250202012132081322688512000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (12358425625589399644997215717577218063394301592484924660725728231468239639157587777908771825725732702855868812689341975164343644250202012132081322688512000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2283059122126 : Int) * 12358425625589399644997215717577218063394301592484924660725728231468239639157587777908771825725732702855868812689341975164343644250202012132081322688512000000000000000000000 ≤ (25661407889514633633395099835711740621523289135978640634713053039834847378086755959883870085998200556989707201683476429744622711560502328983369192549524951548144892912936887 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6526473987804089819353486855109569063855876235357272305504292262977391594995693626161032792413755195078077815729726552012995532314937994423818107011810439804442874124173312 rfl
  have hInt115 : (25661407889514633633395099835711740621523289135978640634713053039834847378086755959883870085998200556989707201683476429744622711560502328983369192549524951548144892912936887 : Int) * 1099511627776 < ((2283059122126 : Int)+1) * 12358425625589399644997215717577218063394301592484924660725728231468239639157587777908771825725732702855868812689341975164343644250202012132081322688512000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5831951637785309825643728862467648999538425357127652355221435968490848044161894151747739033311977507777790996959615423151348111935264017708263215676701560195557125875826687 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G036082F00LogY * q11EdgeS003G036082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS003G036082F00LogY) * q11EdgeS003G036082F00LogP6) / ((1 : Rat) - (q11EdgeS003G036082F00LogY ^ 2))))) + ((q11EdgeS003G036082F00LogK : Rat) * L2.lo))) = N3.frac (2283059122126) 1099511627776 := root129_rdn_cert (2283059122126 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (12358425625589399644997215717577218063394301592484924660725728231468239639157587777908771825725732702855868812689341975164343644250202012132081322688512000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2283059122128 : Int)-1) * 12358425625589399644997215717577218063394301592484924660725728231468239639157587777908771825725732702855868812689341975164343644250202012132081322688512000000000000000000000 < (25661407889525907454599642010740894470820055150310119201826955816570435794659470474194351273765935024188126629405690399600999894515717561267356159746769506295364195963033673 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6563745866076442085504720233755744310661318407135652093531687486544862652296522868579884807762245841456070954392657942162714045061192584503613636390742546064601723330101247 rfl
  have hInt119 : (25661407889525907454599642010740894470820055150310119201826955816570435794659470474194351273765935024188126629405690399600999894515717561267356159746769506295364195963033673 : Int) * 1099511627776 ≤ (2283059122128 : Int) * 12358425625589399644997215717577218063394301592484924660725728231468239639157587777908771825725732702855868812689341975164343644250202012132081322688512000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5794679759512957559492495483821473752732983185349272567194040744923376986861064909328887017963486861399797858296684033001629599189009427628467686297769453935398276669898752 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G036082F00LogY * q11EdgeS003G036082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS003G036082F00LogY) * q11EdgeS003G036082F00LogP6) / ((1 : Rat) - (q11EdgeS003G036082F00LogY ^ 2))))) + ((q11EdgeS003G036082F00LogUp - q11EdgeS003G036082F00LogDown) / q11EdgeS003G036082F00LogDown)) + ((q11EdgeS003G036082F00LogK : Rat) * L2.hi))) = N3.frac (2283059122128) 1099511627776 := root129_rup_cert (2283059122128 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G036082F00LogPositive.lo = N3.frac (1141529561063) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G036082F00LogPositive.hi = N3.frac (142691195133) (68719476736) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2283059122126 : Int) * 549755813888 = (1141529561063 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G036082F00LogY * q11EdgeS003G036082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS003G036082F00LogY) * q11EdgeS003G036082F00LogP6) / ((1 : Rat) - (q11EdgeS003G036082F00LogY ^ 2))))) + ((q11EdgeS003G036082F00LogK : Rat) * L2.lo))) = q11EdgeS003G036082F00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2283059122128 : Int) * 68719476736 = (142691195133 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G036082F00LogY * q11EdgeS003G036082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS003G036082F00LogY) * q11EdgeS003G036082F00LogP6) / ((1 : Rat) - (q11EdgeS003G036082F00LogY ^ 2))))) + ((q11EdgeS003G036082F00LogUp - q11EdgeS003G036082F00LogDown) / q11EdgeS003G036082F00LogDown)) + ((q11EdgeS003G036082F00LogK : Rat) * L2.hi))) = q11EdgeS003G036082F00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G036082F00LogValue : QI := ⟨((1141529561063 : Rat) / 549755813888), ((142691195133 : Rat) / 68719476736)⟩
theorem q11EdgeS003G036082F00LogValue_exact : logI q11EdgeS003G036082F00LogArgument = q11EdgeS003G036082F00LogValue := by
  refine q11LogI082_exact q11EdgeS003G036082F00LogArgument q11EdgeS003G036082F00LogK q11EdgeS003G036082F00LogPositive q11EdgeS003G036082F00LogValue q11EdgeS003G036082F00LogK_exact q11EdgeS003G036082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082F00LogArgument = N3.frac (53864000797845168247213270459501704790201) (6753306188322459053755329023280025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6753306188322459053755329023280025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6753306188322459053755329023280024999999 rfl
  have hInt7 : (0 : Int) * 6753306188322459053755329023280025000000 < (53864000797845168247213270459501704790201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53864000797845168247213270459501704790200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G036082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G036082F00LogPositive.lo = N3.frac (1141529561063) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G036082F00LogPositive.hi = N3.frac (142691195133) (68719476736) := rfl
  have hBridge11 : q11EdgeS003G036082F00LogValue.lo = N3.frac (1141529561063) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G036082F00LogValue.hi = N3.frac (142691195133) (68719476736) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1141529561063 : Int) * 549755813888 = (1141529561063 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G036082F00LogPositive.lo = q11EdgeS003G036082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (142691195133 : Int) * 68719476736 = (142691195133 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS003G036082F00LogPositive.hi = q11EdgeS003G036082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G036082F00AtanMagnitude : Rat := ((32640059284854002307 : Rat) / 5821670918750000000)
def q11EdgeS003G036082F00AtanReduced : Rat := ((5821670918750000000 : Rat) / 32640059284854002307)
def q11EdgeS003G036082F00AtanRatio : Rat := ((-9353375609854002307 : Rat) / 136381908058166009228)
def q11EdgeS003G036082F00AtanDown : Rat := ((-75406961147 : Rat) / 1099511627776)
def q11EdgeS003G036082F00AtanUp : Rat := ((-37703480573 : Rat) / 549755813888)
def q11EdgeS003G036082F00AtanIndex : Nat := 1
theorem q11EdgeS003G036082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G036082F00AtanArgument = q11EdgeS003G036082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS003G036082F00AtanArgument = N3.frac (32640059284854002307) (5821670918750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5821670918750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5821670918749999999 rfl
  have hInt5 : (0 : Int) * 5821670918750000000 ≤ (32640059284854002307 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32640059284854002307 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G036082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G036082F00AtanMagnitude = N3.frac (32640059284854002307) (5821670918750000000) := rfl
  have hInt8 : (5821670918750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5821670918750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (32640059284854002307 : Int) * 5821670918750000000 = (32640059284854002307 : Int) * 5821670918750000000 := rfl
  have hBridge11 : q11EdgeS003G036082F00AtanArgument = q11EdgeS003G036082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G036082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS003G036082F00AtanMagnitude = q11EdgeS003G036082F00AtanReduced := by
  have hBridge1 : q11EdgeS003G036082F00AtanMagnitude = N3.frac (32640059284854002307) (5821670918750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5821670918750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5821670918749999999 rfl
  have hInt5 : (1 : Int) * 5821670918750000000 < (32640059284854002307 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26818388366104002306 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G036082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5821670918750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32640059284854002307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (32640059284854002307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5821670918750000000 * (32640059284854002307 : Int) = (5821670918750000000 : Int) * 1 * (32640059284854002307 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G036082F00AtanMagnitude) = N3.frac (5821670918750000000) (32640059284854002307) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G036082F00AtanReduced = N3.frac (5821670918750000000) (32640059284854002307) := rfl
  have hInt14 : (32640059284854002307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (32640059284854002307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5821670918750000000 : Int) * 32640059284854002307 = (5821670918750000000 : Int) * 32640059284854002307 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G036082F00AtanMagnitude) = q11EdgeS003G036082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G036082F00AtanIndex_exact : atIdx q11EdgeS003G036082F00AtanReduced = q11EdgeS003G036082F00AtanIndex := by
  have hBridge1 : q11EdgeS003G036082F00AtanReduced = N3.frac (5821670918750000000) (32640059284854002307) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (32640059284854002307 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32640059284854002306 rfl
  have hInt12 : (1 : Int) * 32640059284854002307 ≤ (5821670918750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13933308065145997693 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G036082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (32640059284854002307 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32640059284854002306 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (5821670918750000000 : Int) * 8 < (3 : Int) * 32640059284854002307 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51346810504562006920 rfl
  have hBridge25 : q11EdgeS003G036082F00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G036082F00AtanIndex]
theorem q11EdgeS003G036082F00AtanRatio_exact : (q11EdgeS003G036082F00AtanReduced - (q11EdgeS003G036082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS003G036082F00AtanReduced * ((q11EdgeS003G036082F00AtanIndex : Rat) / 4)) = q11EdgeS003G036082F00AtanRatio := by
  have hBridge1 : q11EdgeS003G036082F00AtanReduced = N3.frac (5821670918750000000) (32640059284854002307) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G036082F00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G036082F00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G036082F00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G036082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (32640059284854002307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (130560237139416009228 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5821670918750000000 : Int) * 4 - (1 : Int) * 32640059284854002307) * (130560237139416009228 : Int) = (-9353375609854002307 : Int) * 32640059284854002307 * 4 := rfl
  have hBridge16 : (q11EdgeS003G036082F00AtanReduced - ((q11EdgeS003G036082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-9353375609854002307) (130560237139416009228) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (32640059284854002307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32640059284854002307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5821670918750000000 : Int) * (1 : Int) * (32640059284854002307 : Int) = (1455417729687500000 : Int) * 32640059284854002307 * 4 := rfl
  have hBridge22 : (q11EdgeS003G036082F00AtanReduced * ((q11EdgeS003G036082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (1455417729687500000) (32640059284854002307) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (32640059284854002307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (32640059284854002307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 32640059284854002307 + (1455417729687500000 : Int) * 1) * (32640059284854002307 : Int) = (34095477014541502307 : Int) * 1 * 32640059284854002307 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G036082F00AtanReduced * ((q11EdgeS003G036082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (34095477014541502307) (32640059284854002307) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (130560237139416009228 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (32640059284854002307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (136381908058166009228 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34095477014541502307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-9353375609854002307 : Int) * 32640059284854002307 * (136381908058166009228 : Int) = (-9353375609854002307 : Int) * 130560237139416009228 * (34095477014541502307 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G036082F00AtanReduced - ((q11EdgeS003G036082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G036082F00AtanReduced * ((q11EdgeS003G036082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-9353375609854002307) (136381908058166009228) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G036082F00AtanRatio = N3.frac (-9353375609854002307) (136381908058166009228) := rfl
  have hInt35 : (136381908058166009228 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (136381908058166009228 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-9353375609854002307 : Int) * 136381908058166009228 = (-9353375609854002307 : Int) * 136381908058166009228 := rfl
  have hBridge38 : ((q11EdgeS003G036082F00AtanReduced - ((q11EdgeS003G036082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G036082F00AtanReduced * ((q11EdgeS003G036082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G036082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G036082F00AtanDown_exact : rdn q11EdgeS003G036082F00AtanRatio = q11EdgeS003G036082F00AtanDown := by
  have hBridge1 : q11EdgeS003G036082F00AtanRatio = N3.frac (-9353375609854002307) (136381908058166009228) := rfl
  have hInt2 : 0 < (136381908058166009228 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-75406961147 : Int) * 136381908058166009228 ≤ (-9353375609854002307 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 104939691653810185284 rfl
  have hInt4 : (-9353375609854002307 : Int) * 1099511627776 < ((-75406961147 : Int)+1) * 136381908058166009228 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31442216404355823943 rfl
  have hBridge5 : (rdn q11EdgeS003G036082F00AtanRatio) = N3.frac (-75406961147) 1099511627776 := root129_rdn_cert (-75406961147 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G036082F00AtanDown = N3.frac (-75406961147) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-75406961147 : Int) * 1099511627776 = (-75406961147 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G036082F00AtanRatio) = q11EdgeS003G036082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G036082F00AtanUp_exact : rup q11EdgeS003G036082F00AtanRatio = q11EdgeS003G036082F00AtanUp := by
  have hBridge1 : q11EdgeS003G036082F00AtanRatio = N3.frac (-9353375609854002307) (136381908058166009228) := rfl
  have hInt2 : 0 < (136381908058166009228 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-75406961146 : Int)-1) * 136381908058166009228 < (-9353375609854002307 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 104939691653810185283 rfl
  have hInt4 : (-9353375609854002307 : Int) * 1099511627776 ≤ (-75406961146 : Int) * 136381908058166009228 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31442216404355823944 rfl
  have hBridge5 : (rup q11EdgeS003G036082F00AtanRatio) = N3.frac (-75406961146) 1099511627776 := root129_rup_cert (-75406961146 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G036082F00AtanUp = N3.frac (-37703480573) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-75406961146 : Int) * 549755813888 = (-37703480573 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G036082F00AtanRatio) = q11EdgeS003G036082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G036082F00AtanH0 : Rat := ((1276215290722315306770807606376752763056111586754733368259313240466592842925116077652333298920138302679637488812500920737339 : Rat) / (495 * 2 ^ 400))
def q11EdgeS003G036082F00AtanH1 : Rat := ((351446570687724836858972627291713003606895671679616842008576852548701383660708178704669238676973709 : Rat) / (495 * 2 ^ 320))
def q11EdgeS003G036082F00AtanH2 : Rat := ((174332336641687400600478036646828490223428672940985278436010112186906935659 : Rat) / (495 * 2 ^ 240))
def q11EdgeS003G036082F00AtanH3 : Rat := ((144161385224686878995943912723530247380184973418959 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G036082F00AtanH4 : Rat := ((13247008127656094413767455 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G036082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G036082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G036082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G036082F00AtanP1 : Rat := ((5686209789425167555609 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G036082F00AtanP2 : Rat := ((32332981769354608354518962763344532107360881 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G036082F00AtanP3 : Rat := ((183852117458209649062153767110666525935629527159446552330798731529 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G036082F00AtanP4 : Rat := ((1045421710097417460284719170669111882565132146634277957428674881256750935631742769096161 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G036082F00AtanP5 : Rat := ((5944487162033534699353188490227556553546480830339568223996419294751168854752035757996429133845304678635917049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G036082F00AtanP6 : Rat := ((33801601093867317229764151819304140776077385368021866803921434961991619629800943040667865374959865925534651971973276797195418677841 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G036082F00AtanH6_exact : hsum (-q11EdgeS003G036082F00AtanDown ^ 2) 6 0 = q11EdgeS003G036082F00AtanH6 := by
  have hBridge1 : q11EdgeS003G036082F00AtanDown = N3.frac (-75406961147) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-75406961147 : Int) * (-75406961147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5686209789425167555609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G036082F00AtanDown * q11EdgeS003G036082F00AtanDown) = N3.frac (5686209789425167555609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082F00AtanDown ^ 2) = (q11EdgeS003G036082F00AtanDown * q11EdgeS003G036082F00AtanDown) := pow_two q11EdgeS003G036082F00AtanDown
  have hBridge8 : (q11EdgeS003G036082F00AtanDown ^ 2) = N3.frac (5686209789425167555609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082F00AtanDown ^ 2)) = N3.frac (-5686209789425167555609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5686209789425167555609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G036082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G036082F00AtanH5_exact : hsum (-q11EdgeS003G036082F00AtanDown ^ 2) 5 1 = q11EdgeS003G036082F00AtanH5 := by
  have hBridge1 : q11EdgeS003G036082F00AtanDown = N3.frac (-75406961147) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-75406961147 : Int) * (-75406961147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5686209789425167555609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G036082F00AtanDown * q11EdgeS003G036082F00AtanDown) = N3.frac (5686209789425167555609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082F00AtanDown ^ 2) = (q11EdgeS003G036082F00AtanDown * q11EdgeS003G036082F00AtanDown) := pow_two q11EdgeS003G036082F00AtanDown
  have hBridge8 : (q11EdgeS003G036082F00AtanDown ^ 2) = N3.frac (5686209789425167555609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082F00AtanDown ^ 2)) = N3.frac (-5686209789425167555609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5686209789425167555609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5686209789425167555609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G036082F00AtanDown ^ 2)) * q11EdgeS003G036082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G036082F00AtanDown ^ 2)) * q11EdgeS003G036082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G036082F00AtanDown ^ 2)) * q11EdgeS003G036082F00AtanH6)) = q11EdgeS003G036082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082F00AtanDown ^ 2) 5 0 q11EdgeS003G036082F00AtanH6 q11EdgeS003G036082F00AtanH5 q11EdgeS003G036082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_23d77459ad52ae3a : q11EdgeS003G036082F00AtanH4 = N3.frac (13247008127656094413767455) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G036082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082F00AtanH4_exact : hsum (-q11EdgeS003G036082F00AtanDown ^ 2) 4 2 = q11EdgeS003G036082F00AtanH4 := by
  have hBridge1 : q11EdgeS003G036082F00AtanDown = N3.frac (-75406961147) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-75406961147 : Int) * (-75406961147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5686209789425167555609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G036082F00AtanDown * q11EdgeS003G036082F00AtanDown) = N3.frac (5686209789425167555609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082F00AtanDown ^ 2) = (q11EdgeS003G036082F00AtanDown * q11EdgeS003G036082F00AtanDown) := pow_two q11EdgeS003G036082F00AtanDown
  have hBridge8 : (q11EdgeS003G036082F00AtanDown ^ 2) = N3.frac (5686209789425167555609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082F00AtanDown ^ 2)) = N3.frac (-5686209789425167555609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5686209789425167555609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082F00AtanH4 = N3.frac (13247008127656094413767455) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_23d77459ad52ae3a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5686209789425167555609 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-5686209789425167555609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G036082F00AtanDown ^ 2)) * q11EdgeS003G036082F00AtanH5) = N3.frac (-5686209789425167555609) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-5686209789425167555609 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13247008127656094413767455 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G036082F00AtanDown ^ 2)) * q11EdgeS003G036082F00AtanH5)) = N3.frac (13247008127656094413767455) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13247008127656094413767455 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13247008127656094413767455 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G036082F00AtanDown ^ 2)) * q11EdgeS003G036082F00AtanH5)) = q11EdgeS003G036082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082F00AtanDown ^ 2) 4 1 q11EdgeS003G036082F00AtanH5 q11EdgeS003G036082F00AtanH4 q11EdgeS003G036082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_29e79df23846d948 : q11EdgeS003G036082F00AtanH3 = N3.frac (144161385224686878995943912723530247380184973418959) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G036082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082F00AtanH3_exact : hsum (-q11EdgeS003G036082F00AtanDown ^ 2) 3 3 = q11EdgeS003G036082F00AtanH3 := by
  have hBridge1 : q11EdgeS003G036082F00AtanDown = N3.frac (-75406961147) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-75406961147 : Int) * (-75406961147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5686209789425167555609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G036082F00AtanDown * q11EdgeS003G036082F00AtanDown) = N3.frac (5686209789425167555609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082F00AtanDown ^ 2) = (q11EdgeS003G036082F00AtanDown * q11EdgeS003G036082F00AtanDown) := pow_two q11EdgeS003G036082F00AtanDown
  have hBridge8 : (q11EdgeS003G036082F00AtanDown ^ 2) = N3.frac (5686209789425167555609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082F00AtanDown ^ 2)) = N3.frac (-5686209789425167555609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5686209789425167555609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082F00AtanH3 = N3.frac (144161385224686878995943912723530247380184973418959) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_29e79df23846d948
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082F00AtanH4 = N3.frac (13247008127656094413767455) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_23d77459ad52ae3a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-5686209789425167555609 : Int) * (13247008127656094413767455 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-75325267296072843745840816483110223678906905095 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G036082F00AtanDown ^ 2)) * q11EdgeS003G036082F00AtanH4) = N3.frac (-75325267296072843745840816483110223678906905095) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-75325267296072843745840816483110223678906905095 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144161385224686878995943912723530247380184973418959 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G036082F00AtanDown ^ 2)) * q11EdgeS003G036082F00AtanH4)) = N3.frac (144161385224686878995943912723530247380184973418959) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144161385224686878995943912723530247380184973418959 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144161385224686878995943912723530247380184973418959 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G036082F00AtanDown ^ 2)) * q11EdgeS003G036082F00AtanH4)) = q11EdgeS003G036082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082F00AtanDown ^ 2) 3 2 q11EdgeS003G036082F00AtanH4 q11EdgeS003G036082F00AtanH3 q11EdgeS003G036082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e07174d3f7ae80d4 : q11EdgeS003G036082F00AtanH2 = N3.frac (174332336641687400600478036646828490223428672940985278436010112186906935659) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G036082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082F00AtanH2_exact : hsum (-q11EdgeS003G036082F00AtanDown ^ 2) 2 4 = q11EdgeS003G036082F00AtanH2 := by
  have hBridge1 : q11EdgeS003G036082F00AtanDown = N3.frac (-75406961147) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-75406961147 : Int) * (-75406961147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5686209789425167555609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G036082F00AtanDown * q11EdgeS003G036082F00AtanDown) = N3.frac (5686209789425167555609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082F00AtanDown ^ 2) = (q11EdgeS003G036082F00AtanDown * q11EdgeS003G036082F00AtanDown) := pow_two q11EdgeS003G036082F00AtanDown
  have hBridge8 : (q11EdgeS003G036082F00AtanDown ^ 2) = N3.frac (5686209789425167555609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082F00AtanDown ^ 2)) = N3.frac (-5686209789425167555609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5686209789425167555609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082F00AtanH2 = N3.frac (174332336641687400600478036646828490223428672940985278436010112186906935659) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e07174d3f7ae80d4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082F00AtanH3 = N3.frac (144161385224686878995943912723530247380184973418959) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_29e79df23846d948
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-5686209789425167555609 : Int) * (144161385224686878995943912723530247380184973418959 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-117104554274529605653683185344088568698446569940199683605780348212484433 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G036082F00AtanDown ^ 2)) * q11EdgeS003G036082F00AtanH3) = N3.frac (-117104554274529605653683185344088568698446569940199683605780348212484433) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-117104554274529605653683185344088568698446569940199683605780348212484433 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174332336641687400600478036646828490223428672940985278436010112186906935659 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G036082F00AtanDown ^ 2)) * q11EdgeS003G036082F00AtanH3)) = N3.frac (174332336641687400600478036646828490223428672940985278436010112186906935659) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174332336641687400600478036646828490223428672940985278436010112186906935659 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174332336641687400600478036646828490223428672940985278436010112186906935659 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G036082F00AtanDown ^ 2)) * q11EdgeS003G036082F00AtanH3)) = q11EdgeS003G036082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082F00AtanDown ^ 2) 2 3 q11EdgeS003G036082F00AtanH3 q11EdgeS003G036082F00AtanH2 q11EdgeS003G036082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6e84305603ded58f : q11EdgeS003G036082F00AtanH1 = N3.frac (351446570687724836858972627291713003606895671679616842008576852548701383660708178704669238676973709) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G036082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082F00AtanH1_exact : hsum (-q11EdgeS003G036082F00AtanDown ^ 2) 1 5 = q11EdgeS003G036082F00AtanH1 := by
  have hBridge1 : q11EdgeS003G036082F00AtanDown = N3.frac (-75406961147) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-75406961147 : Int) * (-75406961147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5686209789425167555609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G036082F00AtanDown * q11EdgeS003G036082F00AtanDown) = N3.frac (5686209789425167555609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082F00AtanDown ^ 2) = (q11EdgeS003G036082F00AtanDown * q11EdgeS003G036082F00AtanDown) := pow_two q11EdgeS003G036082F00AtanDown
  have hBridge8 : (q11EdgeS003G036082F00AtanDown ^ 2) = N3.frac (5686209789425167555609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082F00AtanDown ^ 2)) = N3.frac (-5686209789425167555609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5686209789425167555609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082F00AtanH1 = N3.frac (351446570687724836858972627291713003606895671679616842008576852548701383660708178704669238676973709) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6e84305603ded58f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082F00AtanH2 = N3.frac (174332336641687400600478036646828490223428672940985278436010112186906935659) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e07174d3f7ae80d4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-5686209789425167555609 : Int) * (174332336641687400600478036646828490223428672940985278436010112186906935659 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-991290239225326736205954226263095302550574509230865032685012741964871093097512049119505667561331 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G036082F00AtanDown ^ 2)) * q11EdgeS003G036082F00AtanH2) = N3.frac (-991290239225326736205954226263095302550574509230865032685012741964871093097512049119505667561331) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-991290239225326736205954226263095302550574509230865032685012741964871093097512049119505667561331 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (351446570687724836858972627291713003606895671679616842008576852548701383660708178704669238676973709 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G036082F00AtanDown ^ 2)) * q11EdgeS003G036082F00AtanH2)) = N3.frac (351446570687724836858972627291713003606895671679616842008576852548701383660708178704669238676973709) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (351446570687724836858972627291713003606895671679616842008576852548701383660708178704669238676973709 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (351446570687724836858972627291713003606895671679616842008576852548701383660708178704669238676973709 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G036082F00AtanDown ^ 2)) * q11EdgeS003G036082F00AtanH2)) = q11EdgeS003G036082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082F00AtanDown ^ 2) 1 4 q11EdgeS003G036082F00AtanH2 q11EdgeS003G036082F00AtanH1 q11EdgeS003G036082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8de7f7aa6bce687a : q11EdgeS003G036082F00AtanH0 = N3.frac (1276215290722315306770807606376752763056111586754733368259313240466592842925116077652333298920138302679637488812500920737339) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G036082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082F00AtanH0_exact : hsum (-q11EdgeS003G036082F00AtanDown ^ 2) 0 6 = q11EdgeS003G036082F00AtanH0 := by
  have hBridge1 : q11EdgeS003G036082F00AtanDown = N3.frac (-75406961147) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-75406961147 : Int) * (-75406961147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5686209789425167555609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G036082F00AtanDown * q11EdgeS003G036082F00AtanDown) = N3.frac (5686209789425167555609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082F00AtanDown ^ 2) = (q11EdgeS003G036082F00AtanDown * q11EdgeS003G036082F00AtanDown) := pow_two q11EdgeS003G036082F00AtanDown
  have hBridge8 : (q11EdgeS003G036082F00AtanDown ^ 2) = N3.frac (5686209789425167555609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082F00AtanDown ^ 2)) = N3.frac (-5686209789425167555609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5686209789425167555609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082F00AtanH0 = N3.frac (1276215290722315306770807606376752763056111586754733368259313240466592842925116077652333298920138302679637488812500920737339) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8de7f7aa6bce687a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082F00AtanH1 = N3.frac (351446570687724836858972627291713003606895671679616842008576852548701383660708178704669238676973709) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6e84305603ded58f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-5686209789425167555609 : Int) * (351446570687724836858972627291713003606895671679616842008576852548701383660708178704669238676973709 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-1998398930704445108872383764738114737092780695732270591863141021027729973220313689341150953529923881134581314009088483781 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G036082F00AtanDown ^ 2)) * q11EdgeS003G036082F00AtanH1) = N3.frac (-1998398930704445108872383764738114737092780695732270591863141021027729973220313689341150953529923881134581314009088483781) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-1998398930704445108872383764738114737092780695732270591863141021027729973220313689341150953529923881134581314009088483781 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1276215290722315306770807606376752763056111586754733368259313240466592842925116077652333298920138302679637488812500920737339 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G036082F00AtanDown ^ 2)) * q11EdgeS003G036082F00AtanH1)) = N3.frac (1276215290722315306770807606376752763056111586754733368259313240466592842925116077652333298920138302679637488812500920737339) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1276215290722315306770807606376752763056111586754733368259313240466592842925116077652333298920138302679637488812500920737339 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1276215290722315306770807606376752763056111586754733368259313240466592842925116077652333298920138302679637488812500920737339 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G036082F00AtanDown ^ 2)) * q11EdgeS003G036082F00AtanH1)) = q11EdgeS003G036082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082F00AtanDown ^ 2) 0 5 q11EdgeS003G036082F00AtanH1 q11EdgeS003G036082F00AtanH0 q11EdgeS003G036082F00AtanH1_exact hBridge33
theorem q11EdgeS003G036082F00AtanP0_exact : (q11EdgeS003G036082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G036082F00AtanP0 := by
  have hBridge1 : q11EdgeS003G036082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G036082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c1f51c6faa8057ca : q11EdgeS003G036082F00AtanP1 = N3.frac (5686209789425167555609) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G036082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082F00AtanP1_exact : (q11EdgeS003G036082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G036082F00AtanP1 := by
  have hBridge1 : q11EdgeS003G036082F00AtanP1 = N3.frac (5686209789425167555609) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c1f51c6faa8057ca
  have hBridge2 : q11EdgeS003G036082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G036082F00AtanDown = N3.frac (-75406961147) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-75406961147 : Int) * (-75406961147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5686209789425167555609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G036082F00AtanDown * q11EdgeS003G036082F00AtanDown) = N3.frac (5686209789425167555609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082F00AtanDown ^ 2) = (q11EdgeS003G036082F00AtanDown * q11EdgeS003G036082F00AtanDown) := pow_two q11EdgeS003G036082F00AtanDown
  have hBridge10 : (q11EdgeS003G036082F00AtanDown ^ 2) = N3.frac (5686209789425167555609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5686209789425167555609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5686209789425167555609 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082F00AtanP0 * (q11EdgeS003G036082F00AtanDown ^ 2)) = N3.frac (5686209789425167555609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5686209789425167555609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5686209789425167555609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082F00AtanP0 * (q11EdgeS003G036082F00AtanDown ^ 2)) = q11EdgeS003G036082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082F00AtanDown ^ 2) 0 q11EdgeS003G036082F00AtanP0 q11EdgeS003G036082F00AtanP1 q11EdgeS003G036082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f78f0db203594edf : q11EdgeS003G036082F00AtanP2 = N3.frac (32332981769354608354518962763344532107360881) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G036082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082F00AtanP2_exact : (q11EdgeS003G036082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G036082F00AtanP2 := by
  have hBridge1 : q11EdgeS003G036082F00AtanP2 = N3.frac (32332981769354608354518962763344532107360881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f78f0db203594edf
  have hBridge2 : q11EdgeS003G036082F00AtanP1 = N3.frac (5686209789425167555609) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c1f51c6faa8057ca
  have hBridge3 : q11EdgeS003G036082F00AtanDown = N3.frac (-75406961147) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-75406961147 : Int) * (-75406961147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5686209789425167555609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G036082F00AtanDown * q11EdgeS003G036082F00AtanDown) = N3.frac (5686209789425167555609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082F00AtanDown ^ 2) = (q11EdgeS003G036082F00AtanDown * q11EdgeS003G036082F00AtanDown) := pow_two q11EdgeS003G036082F00AtanDown
  have hBridge10 : (q11EdgeS003G036082F00AtanDown ^ 2) = N3.frac (5686209789425167555609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5686209789425167555609 : Int) * (5686209789425167555609 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (32332981769354608354518962763344532107360881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082F00AtanP1 * (q11EdgeS003G036082F00AtanDown ^ 2)) = N3.frac (32332981769354608354518962763344532107360881) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32332981769354608354518962763344532107360881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (32332981769354608354518962763344532107360881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082F00AtanP1 * (q11EdgeS003G036082F00AtanDown ^ 2)) = q11EdgeS003G036082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082F00AtanDown ^ 2) 1 q11EdgeS003G036082F00AtanP1 q11EdgeS003G036082F00AtanP2 q11EdgeS003G036082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_24663a204d4e1bb5 : q11EdgeS003G036082F00AtanP3 = N3.frac (183852117458209649062153767110666525935629527159446552330798731529) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G036082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082F00AtanP3_exact : (q11EdgeS003G036082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G036082F00AtanP3 := by
  have hBridge1 : q11EdgeS003G036082F00AtanP3 = N3.frac (183852117458209649062153767110666525935629527159446552330798731529) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_24663a204d4e1bb5
  have hBridge2 : q11EdgeS003G036082F00AtanP2 = N3.frac (32332981769354608354518962763344532107360881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f78f0db203594edf
  have hBridge3 : q11EdgeS003G036082F00AtanDown = N3.frac (-75406961147) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-75406961147 : Int) * (-75406961147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5686209789425167555609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G036082F00AtanDown * q11EdgeS003G036082F00AtanDown) = N3.frac (5686209789425167555609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082F00AtanDown ^ 2) = (q11EdgeS003G036082F00AtanDown * q11EdgeS003G036082F00AtanDown) := pow_two q11EdgeS003G036082F00AtanDown
  have hBridge10 : (q11EdgeS003G036082F00AtanDown ^ 2) = N3.frac (5686209789425167555609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32332981769354608354518962763344532107360881 : Int) * (5686209789425167555609 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (183852117458209649062153767110666525935629527159446552330798731529 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082F00AtanP2 * (q11EdgeS003G036082F00AtanDown ^ 2)) = N3.frac (183852117458209649062153767110666525935629527159446552330798731529) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (183852117458209649062153767110666525935629527159446552330798731529 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (183852117458209649062153767110666525935629527159446552330798731529 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082F00AtanP2 * (q11EdgeS003G036082F00AtanDown ^ 2)) = q11EdgeS003G036082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082F00AtanDown ^ 2) 2 q11EdgeS003G036082F00AtanP2 q11EdgeS003G036082F00AtanP3 q11EdgeS003G036082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0720b099e1aef099 : q11EdgeS003G036082F00AtanP4 = N3.frac (1045421710097417460284719170669111882565132146634277957428674881256750935631742769096161) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G036082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082F00AtanP4_exact : (q11EdgeS003G036082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G036082F00AtanP4 := by
  have hBridge1 : q11EdgeS003G036082F00AtanP4 = N3.frac (1045421710097417460284719170669111882565132146634277957428674881256750935631742769096161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0720b099e1aef099
  have hBridge2 : q11EdgeS003G036082F00AtanP3 = N3.frac (183852117458209649062153767110666525935629527159446552330798731529) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_24663a204d4e1bb5
  have hBridge3 : q11EdgeS003G036082F00AtanDown = N3.frac (-75406961147) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-75406961147 : Int) * (-75406961147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5686209789425167555609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G036082F00AtanDown * q11EdgeS003G036082F00AtanDown) = N3.frac (5686209789425167555609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082F00AtanDown ^ 2) = (q11EdgeS003G036082F00AtanDown * q11EdgeS003G036082F00AtanDown) := pow_two q11EdgeS003G036082F00AtanDown
  have hBridge10 : (q11EdgeS003G036082F00AtanDown ^ 2) = N3.frac (5686209789425167555609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (183852117458209649062153767110666525935629527159446552330798731529 : Int) * (5686209789425167555609 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1045421710097417460284719170669111882565132146634277957428674881256750935631742769096161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082F00AtanP3 * (q11EdgeS003G036082F00AtanDown ^ 2)) = N3.frac (1045421710097417460284719170669111882565132146634277957428674881256750935631742769096161) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1045421710097417460284719170669111882565132146634277957428674881256750935631742769096161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1045421710097417460284719170669111882565132146634277957428674881256750935631742769096161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082F00AtanP3 * (q11EdgeS003G036082F00AtanDown ^ 2)) = q11EdgeS003G036082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082F00AtanDown ^ 2) 3 q11EdgeS003G036082F00AtanP3 q11EdgeS003G036082F00AtanP4 q11EdgeS003G036082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_526b5194e2f3ab6c : q11EdgeS003G036082F00AtanP5 = N3.frac (5944487162033534699353188490227556553546480830339568223996419294751168854752035757996429133845304678635917049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G036082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082F00AtanP5_exact : (q11EdgeS003G036082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G036082F00AtanP5 := by
  have hBridge1 : q11EdgeS003G036082F00AtanP5 = N3.frac (5944487162033534699353188490227556553546480830339568223996419294751168854752035757996429133845304678635917049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_526b5194e2f3ab6c
  have hBridge2 : q11EdgeS003G036082F00AtanP4 = N3.frac (1045421710097417460284719170669111882565132146634277957428674881256750935631742769096161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0720b099e1aef099
  have hBridge3 : q11EdgeS003G036082F00AtanDown = N3.frac (-75406961147) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-75406961147 : Int) * (-75406961147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5686209789425167555609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G036082F00AtanDown * q11EdgeS003G036082F00AtanDown) = N3.frac (5686209789425167555609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082F00AtanDown ^ 2) = (q11EdgeS003G036082F00AtanDown * q11EdgeS003G036082F00AtanDown) := pow_two q11EdgeS003G036082F00AtanDown
  have hBridge10 : (q11EdgeS003G036082F00AtanDown ^ 2) = N3.frac (5686209789425167555609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1045421710097417460284719170669111882565132146634277957428674881256750935631742769096161 : Int) * (5686209789425167555609 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (5944487162033534699353188490227556553546480830339568223996419294751168854752035757996429133845304678635917049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082F00AtanP4 * (q11EdgeS003G036082F00AtanDown ^ 2)) = N3.frac (5944487162033534699353188490227556553546480830339568223996419294751168854752035757996429133845304678635917049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5944487162033534699353188490227556553546480830339568223996419294751168854752035757996429133845304678635917049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (5944487162033534699353188490227556553546480830339568223996419294751168854752035757996429133845304678635917049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082F00AtanP4 * (q11EdgeS003G036082F00AtanDown ^ 2)) = q11EdgeS003G036082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082F00AtanDown ^ 2) 4 q11EdgeS003G036082F00AtanP4 q11EdgeS003G036082F00AtanP5 q11EdgeS003G036082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7c8b34901df82652 : q11EdgeS003G036082F00AtanP6 = N3.frac (33801601093867317229764151819304140776077385368021866803921434961991619629800943040667865374959865925534651971973276797195418677841) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G036082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082F00AtanP6_exact : (q11EdgeS003G036082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G036082F00AtanP6 := by
  have hBridge1 : q11EdgeS003G036082F00AtanP6 = N3.frac (33801601093867317229764151819304140776077385368021866803921434961991619629800943040667865374959865925534651971973276797195418677841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7c8b34901df82652
  have hBridge2 : q11EdgeS003G036082F00AtanP5 = N3.frac (5944487162033534699353188490227556553546480830339568223996419294751168854752035757996429133845304678635917049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_526b5194e2f3ab6c
  have hBridge3 : q11EdgeS003G036082F00AtanDown = N3.frac (-75406961147) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-75406961147 : Int) * (-75406961147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5686209789425167555609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G036082F00AtanDown * q11EdgeS003G036082F00AtanDown) = N3.frac (5686209789425167555609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082F00AtanDown ^ 2) = (q11EdgeS003G036082F00AtanDown * q11EdgeS003G036082F00AtanDown) := pow_two q11EdgeS003G036082F00AtanDown
  have hBridge10 : (q11EdgeS003G036082F00AtanDown ^ 2) = N3.frac (5686209789425167555609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5944487162033534699353188490227556553546480830339568223996419294751168854752035757996429133845304678635917049 : Int) * (5686209789425167555609 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (33801601093867317229764151819304140776077385368021866803921434961991619629800943040667865374959865925534651971973276797195418677841 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082F00AtanP5 * (q11EdgeS003G036082F00AtanDown ^ 2)) = N3.frac (33801601093867317229764151819304140776077385368021866803921434961991619629800943040667865374959865925534651971973276797195418677841) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33801601093867317229764151819304140776077385368021866803921434961991619629800943040667865374959865925534651971973276797195418677841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (33801601093867317229764151819304140776077385368021866803921434961991619629800943040667865374959865925534651971973276797195418677841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082F00AtanP5 * (q11EdgeS003G036082F00AtanDown ^ 2)) = q11EdgeS003G036082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082F00AtanDown ^ 2) 5 q11EdgeS003G036082F00AtanP5 q11EdgeS003G036082F00AtanP6 q11EdgeS003G036082F00AtanP5_exact hBridge19
def q11EdgeS003G036082F00AtanSeries : QI := ⟨((-1512440813976360020948712018513759287569153035228471660904569999144262237773610881265275299354514634669186397938861640459823712550644474822096004127333158871269 : Rat) / (6435 * 2 ^ 520)), ((-1512440813956269045640168420775783294625856480491038434749553653134989296322835328930381775226827605410225218689503588348567972704054062390980325720534306397979 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS003G036082F00AtanShifted : QI := ⟨((371792039264403964357084563545488574089241200932723282795106416002665259269394944595082344106923540047147251992855716892249208750425374556752058631408771451688449610357835307 : Rat) / (613689422607421875 * 2 ^ 520)), ((371792039266319989075628433582654832563515367648299644595123311503391492919624296086510003572031548046030485114442946828136988139844414450148870917745386926029261709056768469 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS003G036082F00AtanPositive : QI := ⟨((2936975529085179572349081370398116375569260748627689863674559878021268100535333082857576560385095216452066204313821780944752899782974456322294525079199605094468583966964090411 : Rat) / (613689422607421875 * 2 ^ 520)), ((2936975529087095597078157374716188470510302353192809025746833819305137895145724924325853530340135264831286358957467607506273657078573920744163493888472606820958480603181840853 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS003G036082F00AtanValue : QI := ⟨((1533041005077 : Rat) / 1099511627776), ((1533041005079 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_4921820ae6c8dec3 : q11EdgeS003G036082F00AtanSeries.lo = N3.frac (-1512440813976360020948712018513759287569153035228471660904569999144262237773610881265275299354514634669186397938861640459823712550644474822096004127333158871269) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G036082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a99ed18ccbefd38b : q11EdgeS003G036082F00AtanSeries.hi = N3.frac (-1512440813956269045640168420775783294625856480491038434749553653134989296322835328930381775226827605410225218689503588348567972704054062390980325720534306397979) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G036082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082F00AtanSeries_exact : atser q11EdgeS003G036082F00AtanRatio = q11EdgeS003G036082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G036082F00AtanRatio q11EdgeS003G036082F00AtanDown q11EdgeS003G036082F00AtanUp q11EdgeS003G036082F00AtanH0 q11EdgeS003G036082F00AtanP6 q11EdgeS003G036082F00AtanSeries
    q11EdgeS003G036082F00AtanDown_exact q11EdgeS003G036082F00AtanUp_exact q11EdgeS003G036082F00AtanH0_exact q11EdgeS003G036082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082F00AtanDown = N3.frac (-75406961147) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G036082F00AtanUp = N3.frac (-37703480573) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G036082F00AtanH0 = N3.frac (1276215290722315306770807606376752763056111586754733368259313240466592842925116077652333298920138302679637488812500920737339) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8de7f7aa6bce687a
  have hBridge7 : q11EdgeS003G036082F00AtanP6 = N3.frac (33801601093867317229764151819304140776077385368021866803921434961991619629800943040667865374959865925534651971973276797195418677841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7c8b34901df82652
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-75406961147 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75406961146 rfl
  have hBridge11 : q11EdgeS003G036082F00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (-75406961147 : Int) * (1276215290722315306770807606376752763056111586754733368259313240466592842925116077652333298920138302679637488812500920737339 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (-96235516842704939903549675207863865047797103403310698918674476544767034657922501897994532045565206046029950106928904097942248565167833 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G036082F00AtanDown * q11EdgeS003G036082F00AtanH0) = N3.frac (-96235516842704939903549675207863865047797103403310698918674476544767034657922501897994532045565206046029950106928904097942248565167833) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G036082F00AtanDown) = N3.frac (75406961147) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-75406961147) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (75406961147 : Int) * (33801601093867317229764151819304140776077385368021866803921434961991619629800943040667865374959865925534651971973276797195418677841 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2548876020391645490317949068211676708077885825511771206329712713419389483164002235211601765261025196531120696452755816368391534806354396843627 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G036082F00AtanDown) * q11EdgeS003G036082F00AtanP6) = N3.frac (2548876020391645490317949068211676708077885825511771206329712713419389483164002235211601765261025196531120696452755816368391534806354396843627) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2548876020391645490317949068211676708077885825511771206329712713419389483164002235211601765261025196531120696452755816368391534806354396843627 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2548876020391645490317949068211676708077885825511771206329712713419389483164002235211601765261025196531120696452755816368391534806354396843627 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G036082F00AtanDown) * q11EdgeS003G036082F00AtanP6) / (13 : Rat)) = N3.frac (2548876020391645490317949068211676708077885825511771206329712713419389483164002235211601765261025196531120696452755816368391534806354396843627) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt33 : ((-96235516842704939903549675207863865047797103403310698918674476544767034657922501897994532045565206046029950106928904097942248565167833 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2548876020391645490317949068211676708077885825511771206329712713419389483164002235211601765261025196531120696452755816368391534806354396843627 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-1512440813976360020948712018513759287569153035228471660904569999144262237773610881265275299354514634669186397938861640459823712550644474822096004127333158871269 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G036082F00AtanDown * q11EdgeS003G036082F00AtanH0) - (((-q11EdgeS003G036082F00AtanDown) * q11EdgeS003G036082F00AtanP6) / (13 : Rat))) = N3.frac (-1512440813976360020948712018513759287569153035228471660904569999144262237773610881265275299354514634669186397938861640459823712550644474822096004127333158871269) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt38 : ((-96235516842704939903549675207863865047797103403310698918674476544767034657922501897994532045565206046029950106928904097942248565167833 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2548876020391645490317949068211676708077885825511771206329712713419389483164002235211601765261025196531120696452755816368391534806354396843627 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-1512440813976357497561451830784723872799575505668530663797602742490767971358024596069686966992301775183438789523917074650334224322386270114476545836480283680539 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G036082F00AtanDown * q11EdgeS003G036082F00AtanH0) + (((-q11EdgeS003G036082F00AtanDown) * q11EdgeS003G036082F00AtanP6) / (13 : Rat))) = N3.frac (-1512440813976357497561451830784723872799575505668530663797602742490767971358024596069686966992301775183438789523917074650334224322386270114476545836480283680539) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-37703480573 : Int) * 1099511627776 - (-75406961147 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G036082F00AtanUp - q11EdgeS003G036082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt48 : ((-1512440813976357497561451830784723872799575505668530663797602742490767971358024596069686966992301775183438789523917074650334224322386270114476545836480283680539 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-1512440813956269045640168420775783294625856480491038434749553653134989296322835328930381775226827605410225218689503588348567972704054062390980325720534306397979 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G036082F00AtanDown * q11EdgeS003G036082F00AtanH0) + (((-q11EdgeS003G036082F00AtanDown) * q11EdgeS003G036082F00AtanP6) / (13 : Rat))) + (q11EdgeS003G036082F00AtanUp - q11EdgeS003G036082F00AtanDown)) = N3.frac (-1512440813956269045640168420775783294625856480491038434749553653134989296322835328930381775226827605410225218689503588348567972704054062390980325720534306397979) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G036082F00AtanSeries.lo = N3.frac (-1512440813976360020948712018513759287569153035228471660904569999144262237773610881265275299354514634669186397938861640459823712550644474822096004127333158871269) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4921820ae6c8dec3
  have hBridge53 : q11EdgeS003G036082F00AtanSeries.hi = N3.frac (-1512440813956269045640168420775783294625856480491038434749553653134989296322835328930381775226827605410225218689503588348567972704054062390980325720534306397979) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a99ed18ccbefd38b
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt56 : (-1512440813976360020948712018513759287569153035228471660904569999144262237773610881265275299354514634669186397938861640459823712550644474822096004127333158871269 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (-1512440813976360020948712018513759287569153035228471660904569999144262237773610881265275299354514634669186397938861640459823712550644474822096004127333158871269 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G036082F00AtanDown * q11EdgeS003G036082F00AtanH0) - (((-q11EdgeS003G036082F00AtanDown) * q11EdgeS003G036082F00AtanP6) / (13 : Rat))) = q11EdgeS003G036082F00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt60 : (-1512440813956269045640168420775783294625856480491038434749553653134989296322835328930381775226827605410225218689503588348567972704054062390980325720534306397979 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (-1512440813956269045640168420775783294625856480491038434749553653134989296322835328930381775226827605410225218689503588348567972704054062390980325720534306397979 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G036082F00AtanDown * q11EdgeS003G036082F00AtanH0) + (((-q11EdgeS003G036082F00AtanDown) * q11EdgeS003G036082F00AtanP6) / (13 : Rat))) + (q11EdgeS003G036082F00AtanUp - q11EdgeS003G036082F00AtanDown)) = q11EdgeS003G036082F00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_ed192795b164584b : q11EdgeS003G036082F00AtanShifted.lo = N3.frac (371792039264403964357084563545488574089241200932723282795106416002665259269394944595082344106923540047147251992855716892249208750425374556752058631408771451688449610357835307) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G036082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8390e622b7272ed2 : q11EdgeS003G036082F00AtanShifted.hi = N3.frac (371792039266319989075628433582654832563515367648299644595123311503391492919624296086510003572031548046030485114442946828136988139844414450148870917745386926029261709056768469) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G036082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082F00AtanShifted_exact : atanS q11EdgeS003G036082F00AtanReduced = q11EdgeS003G036082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G036082F00AtanReduced q11EdgeS003G036082F00AtanRatio q11EdgeS003G036082F00AtanIndex q11EdgeS003G036082F00AtanSeries q11EdgeS003G036082F00AtanShifted
    q11EdgeS003G036082F00AtanIndex_exact q11EdgeS003G036082F00AtanRatio_exact q11EdgeS003G036082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G036082F00AtanSeries.lo = N3.frac (-1512440813976360020948712018513759287569153035228471660904569999144262237773610881265275299354514634669186397938861640459823712550644474822096004127333158871269) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4921820ae6c8dec3
  have hBridge9 : q11EdgeS003G036082F00AtanSeries.hi = N3.frac (-1512440813956269045640168420775783294625856480491038434749553653134989296322835328930381775226827605410225218689503588348567972704054062390980325720534306397979) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a99ed18ccbefd38b
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (-1512440813976360020948712018513759287569153035228471660904569999144262237773610881265275299354514634669186397938861640459823712550644474822096004127333158871269 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (371792039264403964357084563545488574089241200932723282795106416002665259269394944595082344106923540047147251992855716892249208750425374556752058631408771451688449610357835307 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G036082F00AtanSeries.lo) = N3.frac (371792039264403964357084563545488574089241200932723282795106416002665259269394944595082344106923540047147251992855716892249208750425374556752058631408771451688449610357835307) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (-1512440813956269045640168420775783294625856480491038434749553653134989296322835328930381775226827605410225218689503588348567972704054062390980325720534306397979 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (371792039266319989075628433582654832563515367648299644595123311503391492919624296086510003572031548046030485114442946828136988139844414450148870917745386926029261709056768469 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G036082F00AtanSeries.hi) = N3.frac (371792039266319989075628433582654832563515367648299644595123311503391492919624296086510003572031548046030485114442946828136988139844414450148870917745386926029261709056768469) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G036082F00AtanShifted.lo = N3.frac (371792039264403964357084563545488574089241200932723282795106416002665259269394944595082344106923540047147251992855716892249208750425374556752058631408771451688449610357835307) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ed192795b164584b
  have hBridge21 : q11EdgeS003G036082F00AtanShifted.hi = N3.frac (371792039266319989075628433582654832563515367648299644595123311503391492919624296086510003572031548046030485114442946828136988139844414450148870917745386926029261709056768469) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8390e622b7272ed2
  have hInt22 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (371792039264403964357084563545488574089241200932723282795106416002665259269394944595082344106923540047147251992855716892249208750425374556752058631408771451688449610357835307 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (371792039264403964357084563545488574089241200932723282795106416002665259269394944595082344106923540047147251992855716892249208750425374556752058631408771451688449610357835307 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G036082F00AtanSeries.lo) = q11EdgeS003G036082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (371792039266319989075628433582654832563515367648299644595123311503391492919624296086510003572031548046030485114442946828136988139844414450148870917745386926029261709056768469 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (371792039266319989075628433582654832563515367648299644595123311503391492919624296086510003572031548046030485114442946828136988139844414450148870917745386926029261709056768469 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G036082F00AtanSeries.hi) = q11EdgeS003G036082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G036082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_a502909fba549735 : q11EdgeS003G036082F00AtanPositive.lo = N3.frac (2936975529085179572349081370398116375569260748627689863674559878021268100535333082857576560385095216452066204313821780944752899782974456322294525079199605094468583966964090411) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G036082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_683f72d55ed98a1e : q11EdgeS003G036082F00AtanPositive.hi = N3.frac (2936975529087095597078157374716188470510302353192809025746833819305137895145724924325853530340135264831286358957467607506273657078573920744163493888472606820958480603181840853) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G036082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082F00AtanPositive_exact : atanP q11EdgeS003G036082F00AtanMagnitude = q11EdgeS003G036082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G036082F00AtanMagnitude q11EdgeS003G036082F00AtanReduced q11EdgeS003G036082F00AtanShifted q11EdgeS003G036082F00AtanPositive
    q11EdgeS003G036082F00AtanReduced_exact q11EdgeS003G036082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082F00AtanMagnitude = N3.frac (32640059284854002307) (5821670918750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5821670918750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5821670918749999999 rfl
  have hInt7 : (1 : Int) * 5821670918750000000 < (32640059284854002307 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26818388366104002306 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G036082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G036082F00AtanShifted.lo = N3.frac (371792039264403964357084563545488574089241200932723282795106416002665259269394944595082344106923540047147251992855716892249208750425374556752058631408771451688449610357835307) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ed192795b164584b
  have hBridge24 : q11EdgeS003G036082F00AtanShifted.hi = N3.frac (371792039266319989075628433582654832563515367648299644595123311503391492919624296086510003572031548046030485114442946828136988139844414450148870917745386926029261709056768469) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8390e622b7272ed2
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (371792039266319989075628433582654832563515367648299644595123311503391492919624296086510003572031548046030485114442946828136988139844414450148870917745386926029261709056768469 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2936975529085179572349081370398116375569260748627689863674559878021268100535333082857576560385095216452066204313821780944752899782974456322294525079199605094468583966964090411 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G036082F00AtanShifted.hi) = N3.frac (2936975529085179572349081370398116375569260748627689863674559878021268100535333082857576560385095216452066204313821780944752899782974456322294525079199605094468583966964090411) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (371792039264403964357084563545488574089241200932723282795106416002665259269394944595082344106923540047147251992855716892249208750425374556752058631408771451688449610357835307 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2936975529087095597078157374716188470510302353192809025746833819305137895145724924325853530340135264831286358957467607506273657078573920744163493888472606820958480603181840853 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G036082F00AtanShifted.lo) = N3.frac (2936975529087095597078157374716188470510302353192809025746833819305137895145724924325853530340135264831286358957467607506273657078573920744163493888472606820958480603181840853) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G036082F00AtanPositive.lo = N3.frac (2936975529085179572349081370398116375569260748627689863674559878021268100535333082857576560385095216452066204313821780944752899782974456322294525079199605094468583966964090411) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a502909fba549735
  have hBridge46 : q11EdgeS003G036082F00AtanPositive.hi = N3.frac (2936975529087095597078157374716188470510302353192809025746833819305137895145724924325853530340135264831286358957467607506273657078573920744163493888472606820958480603181840853) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_683f72d55ed98a1e
  have hInt47 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (2936975529085179572349081370398116375569260748627689863674559878021268100535333082857576560385095216452066204313821780944752899782974456322294525079199605094468583966964090411 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2936975529085179572349081370398116375569260748627689863674559878021268100535333082857576560385095216452066204313821780944752899782974456322294525079199605094468583966964090411 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G036082F00AtanShifted.hi) = q11EdgeS003G036082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (2936975529087095597078157374716188470510302353192809025746833819305137895145724924325853530340135264831286358957467607506273657078573920744163493888472606820958480603181840853 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2936975529087095597078157374716188470510302353192809025746833819305137895145724924325853530340135264831286358957467607506273657078573920744163493888472606820958480603181840853 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G036082F00AtanShifted.lo) = q11EdgeS003G036082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G036082F00AtanValue_exact : atanI q11EdgeS003G036082F00AtanArgument = q11EdgeS003G036082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G036082F00AtanArgument q11EdgeS003G036082F00AtanMagnitude q11EdgeS003G036082F00AtanPositive q11EdgeS003G036082F00AtanValue
    q11EdgeS003G036082F00AtanMagnitude_exact q11EdgeS003G036082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082F00AtanArgument = N3.frac (32640059284854002307) (5821670918750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5821670918750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5821670918749999999 rfl
  have hInt7 : (0 : Int) * 5821670918750000000 ≤ (32640059284854002307 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32640059284854002307 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G036082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G036082F00AtanPositive.lo = N3.frac (2936975529085179572349081370398116375569260748627689863674559878021268100535333082857576560385095216452066204313821780944752899782974456322294525079199605094468583966964090411) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a502909fba549735
  have hBridge10 : q11EdgeS003G036082F00AtanPositive.hi = N3.frac (2936975529087095597078157374716188470510302353192809025746833819305137895145724924325853530340135264831286358957467607506273657078573920744163493888472606820958480603181840853) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_683f72d55ed98a1e
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1533041005077 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) ≤ (2936975529085179572349081370398116375569260748627689863674559878021268100535333082857576560385095216452066204313821780944752899782974456322294525079199605094468583966964090411 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1562586349091731648864510404437103015573784405646305934743412115336800115665581869802479440262137662133373655828832140062604936171125620466141370332468899210422456737842855936 rfl
  have hInt13 : (2936975529085179572349081370398116375569260748627689863674559878021268100535333082857576560385095216452066204313821780944752899782974456322294525079199605094468583966964090411 : Int) * 1099511627776 < ((1533041005077 : Int)+1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 543840507089435644488977165471457038877624750982406257289085880033061982320826206264904864149581662993221925407252765631826368416151629963675537171294556789577543262157144063 rfl
  have hBridge14 : (rdn q11EdgeS003G036082F00AtanPositive.lo) = N3.frac (1533041005077) 1099511627776 := root129_rdn_cert (1533041005077 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1533041005079 : Int)-1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) < (2936975529087095597078157374716188470510302353192809025746833819305137895145724924325853530340135264831286358957467607506273657078573920744163493888472606820958480603181840853 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1562850961635991259696476797275612345455457730512676281525639284477663355654522895014224264556561102708246052479412094464968359786797037702655074291270032516188161206206332927 rfl
  have hInt17 : (2936975529087095597078157374716188470510302353192809025746833819305137895145724924325853530340135264831286358957467607506273657078573920744163493888472606820958480603181840853 : Int) * 1099511627776 ≤ (1533041005079 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 543575894545176033657010772632947708995951426116035910506858710892198742331885181053160039855158222418349528756672811229462944800480212727161833212493423483811838793793667072 rfl
  have hBridge18 : (rup q11EdgeS003G036082F00AtanPositive.hi) = N3.frac (1533041005079) 1099511627776 := root129_rup_cert (1533041005079 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G036082F00AtanValue.lo = N3.frac (1533041005077) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G036082F00AtanValue.hi = N3.frac (1533041005079) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1533041005077 : Int) * 1099511627776 = (1533041005077 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G036082F00AtanPositive.lo) = q11EdgeS003G036082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1533041005079 : Int) * 1099511627776 = (1533041005079 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G036082F00AtanPositive.hi) = q11EdgeS003G036082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G036082F00 : EV := ⟨⟨((877045635417 : Rat) / 1099511627776), ((438522817711 : Rat) / 549755813888)⟩, ⟨((1141529561063 : Rat) / 1099511627776), ((142691195133 : Rat) / 137438953472)⟩, ⟨((1533041005077 : Rat) / 1099511627776), ((1533041005079 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G036082F00AtU_exact : edge q11EdgeS003G036082F00U q11EdgeS003G036082Y = q11EdgeS003G036082F00 := by
  refine q11Edge082_exact q11EdgeS003G036082F00U q11EdgeS003G036082Y q11EdgeS003G036082F00LogArgument q11EdgeS003G036082F00AtanArgument q11EdgeS003G036082F00LogValue q11EdgeS003G036082F00AtanValue q11EdgeS003G036082F00
    q11EdgeS003G036082F00LogArgument_exact q11EdgeS003G036082F00AtanArgument_exact q11EdgeS003G036082F00LogValue_exact q11EdgeS003G036082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082F00U = N3.frac (228480414993978016149) (82178501983928005000) := rfl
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
  have hInt18 : (0 : Int) * 82178501983928005000 ≤ (228480414993978016149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 228480414993978016149 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G036082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (16435700396785601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16435700396785600 rfl
  have hInt22 : (0 : Int) * 16435700396785601 ≤ (8150339286250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8150339286250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G036082F00LogValue.lo = N3.frac (1141529561063) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G036082F00LogValue.hi = N3.frac (142691195133) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1141529561063 : Int) * (1099511627776 : Int) = (1141529561063 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082F00LogValue.lo) = N3.frac (1141529561063) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (142691195133 : Int) * (137438953472 : Int) = (142691195133 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082F00LogValue.hi) = N3.frac (142691195133) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G036082F00AtanValue.lo = N3.frac (1533041005077) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G036082F00AtanValue.hi = N3.frac (1533041005079) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1141529561063 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (42017933287 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082F00LogValue.lo) - (1 : Rat)) = N3.frac (42017933287) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (90356218484541926167942266880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (228480414993978016149 : Int) * (42017933287 : Int) * (90356218484541926167942266880000 : Int) = (9600274834603042789293290651763 : Int) * 82178501983928005000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G036082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082F00LogValue.lo) - (1 : Rat))) = N3.frac (9600274834603042789293290651763) (90356218484541926167942266880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (16435700396785601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1129452731056774077099278336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (8150339286250000 : Int) * (1533041005077 : Int) * (1129452731056774077099278336 : Int) = (780925270694453675393203125 : Int) * 16435700396785601 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G036082Y * q11EdgeS003G036082F00AtanValue.lo) = N3.frac (780925270694453675393203125) (1129452731056774077099278336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (90356218484541926167942266880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1129452731056774077099278336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (90356218484541926167942266880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((9600274834603042789293290651763 : Int) * 1129452731056774077099278336 + (780925270694453675393203125 : Int) * 90356218484541926167942266880000) * (90356218484541926167942266880000 : Int) = (72074296490159336820749540651763 : Int) * 90356218484541926167942266880000 * 1129452731056774077099278336 := rfl
  have hBridge57 : ((q11EdgeS003G036082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082F00AtanValue.lo)) = N3.frac (72074296490159336820749540651763) (90356218484541926167942266880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((142691195133 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (5252241661 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082F00LogValue.hi) - (1 : Rat)) = N3.frac (5252241661) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11294527310567740770992783360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (228480414993978016149 : Int) * (5252241661 : Int) * (11294527310567740770992783360000 : Int) = (1200034354353940400535908583489 : Int) * 82178501983928005000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS003G036082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082F00LogValue.hi) - (1 : Rat))) = N3.frac (1200034354353940400535908583489) (11294527310567740770992783360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (16435700396785601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1129452731056774077099278336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (8150339286250000 : Int) * (1533041005079 : Int) * (1129452731056774077099278336 : Int) = (780925270695472467803984375 : Int) * 16435700396785601 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G036082Y * q11EdgeS003G036082F00AtanValue.hi) = N3.frac (780925270695472467803984375) (1129452731056774077099278336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11294527310567740770992783360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1129452731056774077099278336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11294527310567740770992783360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1200034354353940400535908583489 : Int) * 1129452731056774077099278336 + (780925270695472467803984375 : Int) * 11294527310567740770992783360000) * (11294527310567740770992783360000 : Int) = (9009287061308665078575752333489 : Int) * 11294527310567740770992783360000 * 1129452731056774077099278336 := rfl
  have hBridge77 : ((q11EdgeS003G036082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082F00AtanValue.hi)) = N3.frac (9009287061308665078575752333489) (11294527310567740770992783360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (90356218484541926167942266880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (877045635417 : Int) * 90356218484541926167942266880000 ≤ (72074296490159336820749540651763 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52781565246954863283226005209088 rfl
  have hInt80 : (72074296490159336820749540651763 : Int) * 1099511627776 < ((877045635417 : Int)+1) * 90356218484541926167942266880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37574653237587062884716261670911 rfl
  have hBridge81 : (rdn ((q11EdgeS003G036082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082F00AtanValue.lo))) = N3.frac (877045635417) 1099511627776 := root129_rdn_cert (877045635417 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11294527310567740770992783360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((877045635422 : Int)-1) * 11294527310567740770992783360000 < (9009287061308665078575752333489 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4023436558658264941725392830463 rfl
  have hInt84 : (9009287061308665078575752333489 : Int) * 1099511627776 ≤ (877045635422 : Int) * 11294527310567740770992783360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7271090751909475829267390529536 rfl
  have hBridge85 : (rup ((q11EdgeS003G036082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082F00AtanValue.hi))) = N3.frac (877045635422) 1099511627776 := root129_rup_cert (877045635422 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G036082F00.g.lo = N3.frac (877045635417) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (877045635417 : Int) * 1099511627776 = (877045635417 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G036082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082F00AtanValue.lo))) = q11EdgeS003G036082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G036082F00.g.hi = N3.frac (438522817711) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (877045635422 : Int) * 549755813888 = (438522817711 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G036082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082F00AtanValue.hi))) = q11EdgeS003G036082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G036082F00.l.lo = N3.frac (1141529561063) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1141529561063 : Int) * 1099511627776 = (1141529561063 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082F00LogValue.lo) = q11EdgeS003G036082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G036082F00.l.hi = N3.frac (142691195133) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (142691195133 : Int) * 137438953472 = (142691195133 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082F00LogValue.hi) = q11EdgeS003G036082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G036082F00.a.lo = N3.frac (1533041005077) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1533041005077 : Int) * 1099511627776 = (1533041005077 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G036082F00AtanValue.lo = q11EdgeS003G036082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G036082F00.a.hi = N3.frac (1533041005079) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1533041005079 : Int) * 1099511627776 = (1533041005079 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G036082F00AtanValue.hi = q11EdgeS003G036082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G036082F00_exact : edge (q11EdgeS003G036082X + frequencyEdge 0) q11EdgeS003G036082Y = q11EdgeS003G036082F00 := by
  rw [q11EdgeS003G036082F00U_exact]
  exact q11EdgeS003G036082F00AtU_exact

end Li2Lean.P0.Q11Data
end
