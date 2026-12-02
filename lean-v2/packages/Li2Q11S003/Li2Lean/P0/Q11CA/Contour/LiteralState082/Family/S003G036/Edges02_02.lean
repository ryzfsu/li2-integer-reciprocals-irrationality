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
def q11EdgeS003G036082P02U : Rat := ((146301913010050011149 : Rat) / 82178501983928005000)
def q11EdgeS003G036082P02LogArgument : Rat := ((23064950512424994699617621298095024300201 : Rat) / 6753306188322459053755329023280025000000)
def q11EdgeS003G036082P02AtanArgument : Rat := ((146301913010050011149 : Rat) / 40751696431250000000)
theorem q11EdgeS003G036082P02U_exact : q11EdgeS003G036082X - pinnedEdge 2 = q11EdgeS003G036082P02U := by
  have hBridge1 : q11EdgeS003G036082X = N3.frac (187391164002014013649) (82178501983928005000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187391164002014013649 : Int) * 32 - (16 : Int) * 82178501983928005000) * (82178501983928005000 : Int) = (146301913010050011149 : Int) * 82178501983928005000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G036082X - pinnedEdge 2) = N3.frac (146301913010050011149) (82178501983928005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G036082P02U = N3.frac (146301913010050011149) (82178501983928005000) := rfl
  have hInt9 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (146301913010050011149 : Int) * 82178501983928005000 = (146301913010050011149 : Int) * 82178501983928005000 := rfl
  have hBridge12 : (q11EdgeS003G036082X - pinnedEdge 2) = q11EdgeS003G036082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G036082P02LogArgument_exact : q11EdgeS003G036082P02U ^ 2 + q11EdgeS003G036082Y ^ 2 = q11EdgeS003G036082P02LogArgument := by
  have hBridge1 : q11EdgeS003G036082P02U = N3.frac (146301913010050011149) (82178501983928005000) := rfl
  have hInt2 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (146301913010050011149 : Int) * (146301913010050011149 : Int) * (6753306188322459053755329023280025000000 : Int) = (21404249750400240713641058798095024300201 : Int) * 82178501983928005000 * 82178501983928005000 := rfl
  have hBridge6 : (q11EdgeS003G036082P02U * q11EdgeS003G036082P02U) = N3.frac (21404249750400240713641058798095024300201) (6753306188322459053755329023280025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P02U ^ 2) = (q11EdgeS003G036082P02U * q11EdgeS003G036082P02U) := pow_two q11EdgeS003G036082P02U
  have hBridge8 : (q11EdgeS003G036082P02U ^ 2) = N3.frac (21404249750400240713641058798095024300201) (6753306188322459053755329023280025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((21404249750400240713641058798095024300201 : Int) * 270132247532898362150213160931201 + (66428030480990159439062500000000 : Int) * 6753306188322459053755329023280025000000) * (6753306188322459053755329023280025000000 : Int) = (23064950512424994699617621298095024300201 : Int) * 6753306188322459053755329023280025000000 * 270132247532898362150213160931201 := rfl
  have hBridge21 : ((q11EdgeS003G036082P02U ^ 2) + (q11EdgeS003G036082Y ^ 2)) = N3.frac (23064950512424994699617621298095024300201) (6753306188322459053755329023280025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G036082P02LogArgument = N3.frac (23064950512424994699617621298095024300201) (6753306188322459053755329023280025000000) := rfl
  have hInt23 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23064950512424994699617621298095024300201 : Int) * 6753306188322459053755329023280025000000 = (23064950512424994699617621298095024300201 : Int) * 6753306188322459053755329023280025000000 := rfl
  have hBridge26 : ((q11EdgeS003G036082P02U ^ 2) + (q11EdgeS003G036082Y ^ 2)) = q11EdgeS003G036082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G036082P02AtanArgument_exact : q11EdgeS003G036082P02U / q11EdgeS003G036082Y = q11EdgeS003G036082P02AtanArgument := by
  have hBridge1 : q11EdgeS003G036082P02U = N3.frac (146301913010050011149) (82178501983928005000) := rfl
  have hBridge2 : q11EdgeS003G036082Y = N3.frac (8150339286250000) (16435700396785601) := rfl
  have hInt3 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (16435700396785601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (40751696431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8150339286250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (146301913010050011149 : Int) * 16435700396785601 * (40751696431250000000 : Int) = (146301913010050011149 : Int) * 82178501983928005000 * (8150339286250000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G036082P02U / q11EdgeS003G036082Y) = N3.frac (146301913010050011149) (40751696431250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G036082P02AtanArgument = N3.frac (146301913010050011149) (40751696431250000000) := rfl
  have hInt10 : (40751696431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40751696431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (146301913010050011149 : Int) * 40751696431250000000 = (146301913010050011149 : Int) * 40751696431250000000 := rfl
  have hBridge13 : (q11EdgeS003G036082P02U / q11EdgeS003G036082Y) = q11EdgeS003G036082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G036082P02LogK : Int := 2
def q11EdgeS003G036082P02LogDown : Rat := ((938806140847 : Rat) / 1099511627776)
def q11EdgeS003G036082P02LogUp : Rat := ((58675383803 : Rat) / 68719476736)
def q11EdgeS003G036082P02LogY : Rat := ((-160705486929 : Rat) / 2038317768623)
theorem q11EdgeS003G036082P02LogK_exact : logRed q11EdgeS003G036082P02LogArgument = q11EdgeS003G036082P02LogK := by
  have hBridge1 : q11EdgeS003G036082P02LogArgument = N3.frac (23064950512424994699617621298095024300201) (6753306188322459053755329023280025000000) := rfl
  have hInt2 : (6753306188322459053755329023280025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (635268343244796012424929891044062739801 : Int) * 23064950512424994699617621298095024300201 + (-2169668084113796454072960011891093769951 : Int) * 6753306188322459053755329023280025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G036082P02LogArgument.num = (23064950512424994699617621298095024300201 : Int) ∧ q11EdgeS003G036082P02LogArgument.den = (6753306188322459053755329023280025000000 : Nat) := N3.canonical hInt2 (635268343244796012424929891044062739801) (-2169668084113796454072960011891093769951) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 23064950512424994699617621298095024300201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (23064950512424994699617621298095024300201 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 23064950512424994699617621298095024300201 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6753306188322459053755329023280025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6753306188322459053755329023280025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6753306188322459053755329023280025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (27013224753289836215021316093120100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23064950512424994699617621298095024300201 : Int) * 1 * (27013224753289836215021316093120100000000 : Int) = (23064950512424994699617621298095024300201 : Int) * 6753306188322459053755329023280025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G036082P02LogArgument / pow2z (2 : Int)) = N3.frac (23064950512424994699617621298095024300201) (27013224753289836215021316093120100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (27013224753289836215021316093120100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27013224753289836215021316093120099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (23064950512424994699617621298095024300201 : Int) * 3 ≤ (4 : Int) * 27013224753289836215021316093120100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38858047475884360761232400478195327099397 rfl
  have hBridge42 : (q11EdgeS003G036082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (27013224753289836215021316093120100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27013224753289836215021316093120099999999 rfl
  have hInt45 : (2 : Int) * 27013224753289836215021316093120100000000 ≤ (23064950512424994699617621298095024300201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15168402030695311668810231708044872900603 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G036082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 132 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G036082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G036082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 23064950512424994699617621298095024300201 : Int) - (Nat.log2 6753306188322459053755329023280025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G036082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G036082P02LogDown_exact : rdn (q11EdgeS003G036082P02LogArgument / pow2z q11EdgeS003G036082P02LogK) = q11EdgeS003G036082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G036082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G036082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G036082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P02LogArgument = N3.frac (23064950512424994699617621298095024300201) (6753306188322459053755329023280025000000) := rfl
  have hInt10 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (27013224753289836215021316093120100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23064950512424994699617621298095024300201 : Int) * 1 * (27013224753289836215021316093120100000000 : Int) = (23064950512424994699617621298095024300201 : Int) * 6753306188322459053755329023280025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082P02LogArgument / pow2z q11EdgeS003G036082P02LogK) = N3.frac (23064950512424994699617621298095024300201) (27013224753289836215021316093120100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (27013224753289836215021316093120100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (938806140847 : Int) * 27013224753289836215021316093120100000000 ≤ (23064950512424994699617621298095024300201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20606430991879905016569927953552093982976 rfl
  have hInt18 : (23064950512424994699617621298095024300201 : Int) * 1099511627776 < ((938806140847 : Int)+1) * 27013224753289836215021316093120100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6406793761409931198451388139568006017023 rfl
  have hBridge19 : (rdn (q11EdgeS003G036082P02LogArgument / pow2z q11EdgeS003G036082P02LogK)) = N3.frac (938806140847) 1099511627776 := root129_rdn_cert (938806140847 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G036082P02LogDown = N3.frac (938806140847) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (938806140847 : Int) * 1099511627776 = (938806140847 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G036082P02LogArgument / pow2z q11EdgeS003G036082P02LogK)) = q11EdgeS003G036082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G036082P02LogUp_exact : rup (q11EdgeS003G036082P02LogArgument / pow2z q11EdgeS003G036082P02LogK) = q11EdgeS003G036082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G036082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G036082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G036082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P02LogArgument = N3.frac (23064950512424994699617621298095024300201) (6753306188322459053755329023280025000000) := rfl
  have hInt10 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (27013224753289836215021316093120100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23064950512424994699617621298095024300201 : Int) * 1 * (27013224753289836215021316093120100000000 : Int) = (23064950512424994699617621298095024300201 : Int) * 6753306188322459053755329023280025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082P02LogArgument / pow2z q11EdgeS003G036082P02LogK) = N3.frac (23064950512424994699617621298095024300201) (27013224753289836215021316093120100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (27013224753289836215021316093120100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((938806140848 : Int)-1) * 27013224753289836215021316093120100000000 < (23064950512424994699617621298095024300201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20606430991879905016569927953552093982975 rfl
  have hInt18 : (23064950512424994699617621298095024300201 : Int) * 1099511627776 ≤ (938806140848 : Int) * 27013224753289836215021316093120100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6406793761409931198451388139568006017024 rfl
  have hBridge19 : (rup (q11EdgeS003G036082P02LogArgument / pow2z q11EdgeS003G036082P02LogK)) = N3.frac (938806140848) 1099511627776 := root129_rup_cert (938806140848 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G036082P02LogUp = N3.frac (58675383803) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (938806140848 : Int) * 68719476736 = (58675383803 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G036082P02LogArgument / pow2z q11EdgeS003G036082P02LogK)) = q11EdgeS003G036082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G036082P02LogY_exact : logCoordinate q11EdgeS003G036082P02LogDown = q11EdgeS003G036082P02LogY := by
  have hBridge1 : q11EdgeS003G036082P02LogDown = N3.frac (938806140847) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((938806140847 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-160705486929 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G036082P02LogDown - (1 : Rat)) = N3.frac (-160705486929) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((938806140847 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2038317768623 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G036082P02LogDown + (1 : Rat)) = N3.frac (2038317768623) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2038317768623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2038317768623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-160705486929 : Int) * 1099511627776 * (2038317768623 : Int) = (-160705486929 : Int) * 1099511627776 * (2038317768623 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G036082P02LogDown - (1 : Rat)) / (q11EdgeS003G036082P02LogDown + (1 : Rat))) = N3.frac (-160705486929) (2038317768623) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G036082P02LogDown = ((q11EdgeS003G036082P02LogDown - (1 : Rat)) / (q11EdgeS003G036082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G036082P02LogDown = N3.frac (-160705486929) (2038317768623) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G036082P02LogY = N3.frac (-160705486929) (2038317768623) := rfl
  have hInt23 : (2038317768623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2038317768623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-160705486929 : Int) * 2038317768623 = (-160705486929 : Int) * 2038317768623 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G036082P02LogDown = q11EdgeS003G036082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G036082P02LogH0 : Rat := ((477619377546995241842213770877617872655459918821842738915473146357849282155674784243675781240249465649274008564581673891762828 : Rat) / 476628089284191687788657816577285523223499892518456382554392029630008637626387077359772677384846042583357538553338726062184865)
def q11EdgeS003G036082P02LogH1 : Rat := ((115148904004265549338671848071575135808214438364072220213736370207975375747217804816852306727739325729 : Rat) / 344157396095663677757803004050367434391180228673997240301513622968208137992740736446034683713670807555)
def q11EdgeS003G036082P02LogH2 : Rat := ((5546964989116252185139188605382536927749550998187341902483536640005175621728 : Rat) / 27611631689425527134921862491580797972648280561923878431392587405105043655265)
def q11EdgeS003G036082P02LogH3 : Rat := ((190803139165325030923074022292624560103687234143735 : Rat) / 1329163132685778922640586762598804769257654948937357)
def q11EdgeS003G036082P02LogH4 : Rat := ((45934568866488486305136788 : Rat) / 411319193262540330568296771)
def q11EdgeS003G036082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G036082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G036082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G036082P02LogP1 : Rat := ((25826253529086989851041 : Rat) / 4154739325884245763316129)
def q11EdgeS003G036082P02LogP2 : Rat := ((666995371348678197735877188381562135368783681 : Rat) / 17261858866049076917410217696088373626722791544641)
def q11EdgeS003G036082P02LogP3 : Rat := ((17225991563178487621760216042043205197179607243890476619011541661921 : Rat) / 71718523868637732817978863614495579149735793667334749172448278974298814689)
def q11EdgeS003G036082P02LogP4 : Rat := ((444882825400561128838482016126333324137848289442749236538707733456324058487039273371909761 : Rat) / 297971771511397123599829440736248860944744786730733541386591881357755963630078559693536522695818881)
def q11EdgeS003G036082P02LogP5 : Rat := ((11489656639531432982957363863741225282276792363391681706068737755259999243032500796610092312715535876903083911201 : Rat) / 1237995037101796591658851471629313047333765954593393201439979297740282175652953447687721239960639071645084515722957730031649)
def q11EdgeS003G036082P02LogP6 : Rat := ((296734785334696435502114691329708629963345915338120751415625207901508498005942412408523877829704205782034764108776239460157898661410241 : Rat) / 5143546665896360194079654762458563150452239637475539215733763039133395983994462445163389263763330777119698094164689578160246772376491388390362166721)
theorem q11EdgeS003G036082P02LogH6_exact : hsum (q11EdgeS003G036082P02LogY ^ 2) 6 0 = q11EdgeS003G036082P02LogH6 := by
  have hBridge1 : q11EdgeS003G036082P02LogY = N3.frac (-160705486929) (2038317768623) := rfl
  have hInt2 : (2038317768623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2038317768623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4154739325884245763316129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-160705486929 : Int) * (-160705486929 : Int) * (4154739325884245763316129 : Int) = (25826253529086989851041 : Int) * 2038317768623 * 2038317768623 := rfl
  have hBridge6 : (q11EdgeS003G036082P02LogY * q11EdgeS003G036082P02LogY) = N3.frac (25826253529086989851041) (4154739325884245763316129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P02LogY ^ 2) = (q11EdgeS003G036082P02LogY * q11EdgeS003G036082P02LogY) := pow_two q11EdgeS003G036082P02LogY
  have hBridge8 : (q11EdgeS003G036082P02LogY ^ 2) = N3.frac (25826253529086989851041) (4154739325884245763316129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G036082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G036082P02LogH5_exact : hsum (q11EdgeS003G036082P02LogY ^ 2) 5 1 = q11EdgeS003G036082P02LogH5 := by
  have hBridge1 : q11EdgeS003G036082P02LogY = N3.frac (-160705486929) (2038317768623) := rfl
  have hInt2 : (2038317768623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2038317768623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4154739325884245763316129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-160705486929 : Int) * (-160705486929 : Int) * (4154739325884245763316129 : Int) = (25826253529086989851041 : Int) * 2038317768623 * 2038317768623 := rfl
  have hBridge6 : (q11EdgeS003G036082P02LogY * q11EdgeS003G036082P02LogY) = N3.frac (25826253529086989851041) (4154739325884245763316129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P02LogY ^ 2) = (q11EdgeS003G036082P02LogY * q11EdgeS003G036082P02LogY) := pow_two q11EdgeS003G036082P02LogY
  have hBridge8 : (q11EdgeS003G036082P02LogY ^ 2) = N3.frac (25826253529086989851041) (4154739325884245763316129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4154739325884245763316129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (25826253529086989851041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4154739325884245763316129 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G036082P02LogY ^ 2) * q11EdgeS003G036082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G036082P02LogY ^ 2) * q11EdgeS003G036082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G036082P02LogY ^ 2) * q11EdgeS003G036082P02LogH6)) = q11EdgeS003G036082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082P02LogY ^ 2) 5 0 q11EdgeS003G036082P02LogH6 q11EdgeS003G036082P02LogH5 q11EdgeS003G036082P02LogH6_exact hBridge32
theorem q11EdgeS003G036082P02LogH4_exact : hsum (q11EdgeS003G036082P02LogY ^ 2) 4 2 = q11EdgeS003G036082P02LogH4 := by
  have hBridge1 : q11EdgeS003G036082P02LogY = N3.frac (-160705486929) (2038317768623) := rfl
  have hInt2 : (2038317768623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2038317768623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4154739325884245763316129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-160705486929 : Int) * (-160705486929 : Int) * (4154739325884245763316129 : Int) = (25826253529086989851041 : Int) * 2038317768623 * 2038317768623 := rfl
  have hBridge6 : (q11EdgeS003G036082P02LogY * q11EdgeS003G036082P02LogY) = N3.frac (25826253529086989851041) (4154739325884245763316129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P02LogY ^ 2) = (q11EdgeS003G036082P02LogY * q11EdgeS003G036082P02LogY) := pow_two q11EdgeS003G036082P02LogY
  have hBridge8 : (q11EdgeS003G036082P02LogY ^ 2) = N3.frac (25826253529086989851041) (4154739325884245763316129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P02LogH4 = N3.frac (45934568866488486305136788) (411319193262540330568296771) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4154739325884245763316129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (45702132584726703396477419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (25826253529086989851041 : Int) * (1 : Int) * (45702132584726703396477419 : Int) = (25826253529086989851041 : Int) * 4154739325884245763316129 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G036082P02LogY ^ 2) * q11EdgeS003G036082P02LogH5) = N3.frac (25826253529086989851041) (45702132584726703396477419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45702132584726703396477419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (411319193262540330568296771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 45702132584726703396477419 + (25826253529086989851041 : Int) * 9) * (411319193262540330568296771 : Int) = (45934568866488486305136788 : Int) * 9 * 45702132584726703396477419 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G036082P02LogY ^ 2) * q11EdgeS003G036082P02LogH5)) = N3.frac (45934568866488486305136788) (411319193262540330568296771) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (411319193262540330568296771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (411319193262540330568296771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (45934568866488486305136788 : Int) * 411319193262540330568296771 = (45934568866488486305136788 : Int) * 411319193262540330568296771 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G036082P02LogY ^ 2) * q11EdgeS003G036082P02LogH5)) = q11EdgeS003G036082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082P02LogY ^ 2) 4 1 q11EdgeS003G036082P02LogH5 q11EdgeS003G036082P02LogH4 q11EdgeS003G036082P02LogH5_exact hBridge32
theorem q11EdgeS003G036082P02LogH3_exact : hsum (q11EdgeS003G036082P02LogY ^ 2) 3 3 = q11EdgeS003G036082P02LogH3 := by
  have hBridge1 : q11EdgeS003G036082P02LogY = N3.frac (-160705486929) (2038317768623) := rfl
  have hInt2 : (2038317768623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2038317768623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4154739325884245763316129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-160705486929 : Int) * (-160705486929 : Int) * (4154739325884245763316129 : Int) = (25826253529086989851041 : Int) * 2038317768623 * 2038317768623 := rfl
  have hBridge6 : (q11EdgeS003G036082P02LogY * q11EdgeS003G036082P02LogY) = N3.frac (25826253529086989851041) (4154739325884245763316129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P02LogY ^ 2) = (q11EdgeS003G036082P02LogY * q11EdgeS003G036082P02LogY) := pow_two q11EdgeS003G036082P02LogY
  have hBridge8 : (q11EdgeS003G036082P02LogY ^ 2) = N3.frac (25826253529086989851041) (4154739325884245763316129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P02LogH3 = N3.frac (190803139165325030923074022292624560103687234143735) (1329163132685778922640586762598804769257654948937357) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082P02LogH4 = N3.frac (45934568866488486305136788) (411319193262540330568296771) := rfl
  have hInt19 : (4154739325884245763316129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (411319193262540330568296771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (189880447526539846091512394656972109893950706991051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (25826253529086989851041 : Int) * (45934568866488486305136788 : Int) * (189880447526539846091512394656972109893950706991051 : Int) = (131813091255026404508803947950350029962361021812 : Int) * 4154739325884245763316129 * 411319193262540330568296771 := rfl
  have hBridge23 : ((q11EdgeS003G036082P02LogY ^ 2) * q11EdgeS003G036082P02LogH4) = N3.frac (131813091255026404508803947950350029962361021812) (189880447526539846091512394656972109893950706991051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (189880447526539846091512394656972109893950706991051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1329163132685778922640586762598804769257654948937357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 189880447526539846091512394656972109893950706991051 + (131813091255026404508803947950350029962361021812 : Int) * 7) * (1329163132685778922640586762598804769257654948937357 : Int) = (190803139165325030923074022292624560103687234143735 : Int) * 7 * 189880447526539846091512394656972109893950706991051 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G036082P02LogY ^ 2) * q11EdgeS003G036082P02LogH4)) = N3.frac (190803139165325030923074022292624560103687234143735) (1329163132685778922640586762598804769257654948937357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1329163132685778922640586762598804769257654948937357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1329163132685778922640586762598804769257654948937357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (190803139165325030923074022292624560103687234143735 : Int) * 1329163132685778922640586762598804769257654948937357 = (190803139165325030923074022292624560103687234143735 : Int) * 1329163132685778922640586762598804769257654948937357 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G036082P02LogY ^ 2) * q11EdgeS003G036082P02LogH4)) = q11EdgeS003G036082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082P02LogY ^ 2) 3 2 q11EdgeS003G036082P02LogH4 q11EdgeS003G036082P02LogH3 q11EdgeS003G036082P02LogH4_exact hBridge32
theorem q11EdgeS003G036082P02LogH2_exact : hsum (q11EdgeS003G036082P02LogY ^ 2) 2 4 = q11EdgeS003G036082P02LogH2 := by
  have hBridge1 : q11EdgeS003G036082P02LogY = N3.frac (-160705486929) (2038317768623) := rfl
  have hInt2 : (2038317768623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2038317768623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4154739325884245763316129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-160705486929 : Int) * (-160705486929 : Int) * (4154739325884245763316129 : Int) = (25826253529086989851041 : Int) * 2038317768623 * 2038317768623 := rfl
  have hBridge6 : (q11EdgeS003G036082P02LogY * q11EdgeS003G036082P02LogY) = N3.frac (25826253529086989851041) (4154739325884245763316129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P02LogY ^ 2) = (q11EdgeS003G036082P02LogY * q11EdgeS003G036082P02LogY) := pow_two q11EdgeS003G036082P02LogY
  have hBridge8 : (q11EdgeS003G036082P02LogY ^ 2) = N3.frac (25826253529086989851041) (4154739325884245763316129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P02LogH2 = N3.frac (5546964989116252185139188605382536927749550998187341902483536640005175621728) (27611631689425527134921862491580797972648280561923878431392587405105043655265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082P02LogH3 = N3.frac (190803139165325030923074022292624560103687234143735) (1329163132685778922640586762598804769257654948937357) := rfl
  have hInt19 : (4154739325884245763316129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1329163132685778922640586762598804769257654948937357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5522326337885105426984372498316159594529656112384775686278517481021008731053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (25826253529086989851041 : Int) * (190803139165325030923074022292624560103687234143735 : Int) * (5522326337885105426984372498316159594529656112384775686278517481021008731053 : Int) = (4927730246229351630963221413275466643978977160513243241003831796833378135 : Int) * 4154739325884245763316129 * 1329163132685778922640586762598804769257654948937357 := rfl
  have hBridge23 : ((q11EdgeS003G036082P02LogY ^ 2) * q11EdgeS003G036082P02LogH3) = N3.frac (4927730246229351630963221413275466643978977160513243241003831796833378135) (5522326337885105426984372498316159594529656112384775686278517481021008731053) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5522326337885105426984372498316159594529656112384775686278517481021008731053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (27611631689425527134921862491580797972648280561923878431392587405105043655265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5522326337885105426984372498316159594529656112384775686278517481021008731053 + (4927730246229351630963221413275466643978977160513243241003831796833378135 : Int) * 5) * (27611631689425527134921862491580797972648280561923878431392587405105043655265 : Int) = (5546964989116252185139188605382536927749550998187341902483536640005175621728 : Int) * 5 * 5522326337885105426984372498316159594529656112384775686278517481021008731053 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G036082P02LogY ^ 2) * q11EdgeS003G036082P02LogH3)) = N3.frac (5546964989116252185139188605382536927749550998187341902483536640005175621728) (27611631689425527134921862491580797972648280561923878431392587405105043655265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (27611631689425527134921862491580797972648280561923878431392587405105043655265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (27611631689425527134921862491580797972648280561923878431392587405105043655265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5546964989116252185139188605382536927749550998187341902483536640005175621728 : Int) * 27611631689425527134921862491580797972648280561923878431392587405105043655265 = (5546964989116252185139188605382536927749550998187341902483536640005175621728 : Int) * 27611631689425527134921862491580797972648280561923878431392587405105043655265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G036082P02LogY ^ 2) * q11EdgeS003G036082P02LogH3)) = q11EdgeS003G036082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082P02LogY ^ 2) 2 3 q11EdgeS003G036082P02LogH3 q11EdgeS003G036082P02LogH2 q11EdgeS003G036082P02LogH3_exact hBridge32
theorem q11EdgeS003G036082P02LogH1_exact : hsum (q11EdgeS003G036082P02LogY ^ 2) 1 5 = q11EdgeS003G036082P02LogH1 := by
  have hBridge1 : q11EdgeS003G036082P02LogY = N3.frac (-160705486929) (2038317768623) := rfl
  have hInt2 : (2038317768623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2038317768623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4154739325884245763316129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-160705486929 : Int) * (-160705486929 : Int) * (4154739325884245763316129 : Int) = (25826253529086989851041 : Int) * 2038317768623 * 2038317768623 := rfl
  have hBridge6 : (q11EdgeS003G036082P02LogY * q11EdgeS003G036082P02LogY) = N3.frac (25826253529086989851041) (4154739325884245763316129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P02LogY ^ 2) = (q11EdgeS003G036082P02LogY * q11EdgeS003G036082P02LogY) := pow_two q11EdgeS003G036082P02LogY
  have hBridge8 : (q11EdgeS003G036082P02LogY ^ 2) = N3.frac (25826253529086989851041) (4154739325884245763316129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P02LogH1 = N3.frac (115148904004265549338671848071575135808214438364072220213736370207975375747217804816852306727739325729) (344157396095663677757803004050367434391180228673997240301513622968208137992740736446034683713670807555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082P02LogH2 = N3.frac (5546964989116252185139188605382536927749550998187341902483536640005175621728) (27611631689425527134921862491580797972648280561923878431392587405105043655265) := rfl
  have hInt19 : (4154739325884245763316129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (27611631689425527134921862491580797972648280561923878431392587405105043655265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (114719132031887892585934334683455811463726742891332413433837874322736045997580245482011561237890269185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (25826253529086989851041 : Int) * (5546964989116252185139188605382536927749550998187341902483536640005175621728 : Int) * (114719132031887892585934334683455811463726742891332413433837874322736045997580245482011561237890269185 : Int) = (143257324125885584245837796039774781495898490913268926632831961746443249879186444946915163283018848 : Int) * 4154739325884245763316129 * 27611631689425527134921862491580797972648280561923878431392587405105043655265 := rfl
  have hBridge23 : ((q11EdgeS003G036082P02LogY ^ 2) * q11EdgeS003G036082P02LogH2) = N3.frac (143257324125885584245837796039774781495898490913268926632831961746443249879186444946915163283018848) (114719132031887892585934334683455811463726742891332413433837874322736045997580245482011561237890269185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (114719132031887892585934334683455811463726742891332413433837874322736045997580245482011561237890269185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (344157396095663677757803004050367434391180228673997240301513622968208137992740736446034683713670807555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 114719132031887892585934334683455811463726742891332413433837874322736045997580245482011561237890269185 + (143257324125885584245837796039774781495898490913268926632831961746443249879186444946915163283018848 : Int) * 3) * (344157396095663677757803004050367434391180228673997240301513622968208137992740736446034683713670807555 : Int) = (115148904004265549338671848071575135808214438364072220213736370207975375747217804816852306727739325729 : Int) * 3 * 114719132031887892585934334683455811463726742891332413433837874322736045997580245482011561237890269185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G036082P02LogY ^ 2) * q11EdgeS003G036082P02LogH2)) = N3.frac (115148904004265549338671848071575135808214438364072220213736370207975375747217804816852306727739325729) (344157396095663677757803004050367434391180228673997240301513622968208137992740736446034683713670807555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (344157396095663677757803004050367434391180228673997240301513622968208137992740736446034683713670807555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (344157396095663677757803004050367434391180228673997240301513622968208137992740736446034683713670807555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (115148904004265549338671848071575135808214438364072220213736370207975375747217804816852306727739325729 : Int) * 344157396095663677757803004050367434391180228673997240301513622968208137992740736446034683713670807555 = (115148904004265549338671848071575135808214438364072220213736370207975375747217804816852306727739325729 : Int) * 344157396095663677757803004050367434391180228673997240301513622968208137992740736446034683713670807555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G036082P02LogY ^ 2) * q11EdgeS003G036082P02LogH2)) = q11EdgeS003G036082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082P02LogY ^ 2) 1 4 q11EdgeS003G036082P02LogH2 q11EdgeS003G036082P02LogH1 q11EdgeS003G036082P02LogH2_exact hBridge32
theorem q11EdgeS003G036082P02LogH0_exact : hsum (q11EdgeS003G036082P02LogY ^ 2) 0 6 = q11EdgeS003G036082P02LogH0 := by
  have hBridge1 : q11EdgeS003G036082P02LogY = N3.frac (-160705486929) (2038317768623) := rfl
  have hInt2 : (2038317768623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2038317768623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4154739325884245763316129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-160705486929 : Int) * (-160705486929 : Int) * (4154739325884245763316129 : Int) = (25826253529086989851041 : Int) * 2038317768623 * 2038317768623 := rfl
  have hBridge6 : (q11EdgeS003G036082P02LogY * q11EdgeS003G036082P02LogY) = N3.frac (25826253529086989851041) (4154739325884245763316129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P02LogY ^ 2) = (q11EdgeS003G036082P02LogY * q11EdgeS003G036082P02LogY) := pow_two q11EdgeS003G036082P02LogY
  have hBridge8 : (q11EdgeS003G036082P02LogY ^ 2) = N3.frac (25826253529086989851041) (4154739325884245763316129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P02LogH0 = N3.frac (477619377546995241842213770877617872655459918821842738915473146357849282155674784243675781240249465649274008564581673891762828) (476628089284191687788657816577285523223499892518456382554392029630008637626387077359772677384846042583357538553338726062184865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082P02LogH1 = N3.frac (115148904004265549338671848071575135808214438364072220213736370207975375747217804816852306727739325729) (344157396095663677757803004050367434391180228673997240301513622968208137992740736446034683713670807555) := rfl
  have hInt19 : (4154739325884245763316129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (344157396095663677757803004050367434391180228673997240301513622968208137992740736446034683713670807555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (476628089284191687788657816577285523223499892518456382554392029630008637626387077359772677384846042583357538553338726062184865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (25826253529086989851041 : Int) * (115148904004265549338671848071575135808214438364072220213736370207975375747217804816852306727739325729 : Int) * (476628089284191687788657816577285523223499892518456382554392029630008637626387077359772677384846042583357538553338726062184865 : Int) = (991288262803554053555954300332349431960026303386356361081116727840644529287706883903103855403423065916470011242947829577963 : Int) * 4154739325884245763316129 * 344157396095663677757803004050367434391180228673997240301513622968208137992740736446034683713670807555 := rfl
  have hBridge23 : ((q11EdgeS003G036082P02LogY ^ 2) * q11EdgeS003G036082P02LogH1) = N3.frac (991288262803554053555954300332349431960026303386356361081116727840644529287706883903103855403423065916470011242947829577963) (476628089284191687788657816577285523223499892518456382554392029630008637626387077359772677384846042583357538553338726062184865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (476628089284191687788657816577285523223499892518456382554392029630008637626387077359772677384846042583357538553338726062184865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (476628089284191687788657816577285523223499892518456382554392029630008637626387077359772677384846042583357538553338726062184865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 476628089284191687788657816577285523223499892518456382554392029630008637626387077359772677384846042583357538553338726062184865 + (991288262803554053555954300332349431960026303386356361081116727840644529287706883903103855403423065916470011242947829577963 : Int) * 1) * (476628089284191687788657816577285523223499892518456382554392029630008637626387077359772677384846042583357538553338726062184865 : Int) = (477619377546995241842213770877617872655459918821842738915473146357849282155674784243675781240249465649274008564581673891762828 : Int) * 1 * 476628089284191687788657816577285523223499892518456382554392029630008637626387077359772677384846042583357538553338726062184865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G036082P02LogY ^ 2) * q11EdgeS003G036082P02LogH1)) = N3.frac (477619377546995241842213770877617872655459918821842738915473146357849282155674784243675781240249465649274008564581673891762828) (476628089284191687788657816577285523223499892518456382554392029630008637626387077359772677384846042583357538553338726062184865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (476628089284191687788657816577285523223499892518456382554392029630008637626387077359772677384846042583357538553338726062184865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (476628089284191687788657816577285523223499892518456382554392029630008637626387077359772677384846042583357538553338726062184865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (477619377546995241842213770877617872655459918821842738915473146357849282155674784243675781240249465649274008564581673891762828 : Int) * 476628089284191687788657816577285523223499892518456382554392029630008637626387077359772677384846042583357538553338726062184865 = (477619377546995241842213770877617872655459918821842738915473146357849282155674784243675781240249465649274008564581673891762828 : Int) * 476628089284191687788657816577285523223499892518456382554392029630008637626387077359772677384846042583357538553338726062184865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G036082P02LogY ^ 2) * q11EdgeS003G036082P02LogH1)) = q11EdgeS003G036082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082P02LogY ^ 2) 0 5 q11EdgeS003G036082P02LogH1 q11EdgeS003G036082P02LogH0 q11EdgeS003G036082P02LogH1_exact hBridge32
theorem q11EdgeS003G036082P02LogP0_exact : (q11EdgeS003G036082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G036082P02LogP0 := by
  have hBridge1 : q11EdgeS003G036082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G036082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G036082P02LogP1_exact : (q11EdgeS003G036082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G036082P02LogP1 := by
  have hBridge1 : q11EdgeS003G036082P02LogP1 = N3.frac (25826253529086989851041) (4154739325884245763316129) := rfl
  have hBridge2 : q11EdgeS003G036082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G036082P02LogY = N3.frac (-160705486929) (2038317768623) := rfl
  have hInt4 : (2038317768623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2038317768623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4154739325884245763316129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-160705486929 : Int) * (-160705486929 : Int) * (4154739325884245763316129 : Int) = (25826253529086989851041 : Int) * 2038317768623 * 2038317768623 := rfl
  have hBridge8 : (q11EdgeS003G036082P02LogY * q11EdgeS003G036082P02LogY) = N3.frac (25826253529086989851041) (4154739325884245763316129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P02LogY ^ 2) = (q11EdgeS003G036082P02LogY * q11EdgeS003G036082P02LogY) := pow_two q11EdgeS003G036082P02LogY
  have hBridge10 : (q11EdgeS003G036082P02LogY ^ 2) = N3.frac (25826253529086989851041) (4154739325884245763316129) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4154739325884245763316129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4154739325884245763316129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (25826253529086989851041 : Int) * (4154739325884245763316129 : Int) = (25826253529086989851041 : Int) * 1 * 4154739325884245763316129 := rfl
  have hBridge15 : (q11EdgeS003G036082P02LogP0 * (q11EdgeS003G036082P02LogY ^ 2)) = N3.frac (25826253529086989851041) (4154739325884245763316129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4154739325884245763316129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4154739325884245763316129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25826253529086989851041 : Int) * 4154739325884245763316129 = (25826253529086989851041 : Int) * 4154739325884245763316129 := rfl
  have hBridge19 : (q11EdgeS003G036082P02LogP0 * (q11EdgeS003G036082P02LogY ^ 2)) = q11EdgeS003G036082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P02LogY ^ 2) 0 q11EdgeS003G036082P02LogP0 q11EdgeS003G036082P02LogP1 q11EdgeS003G036082P02LogP0_exact hBridge19
theorem q11EdgeS003G036082P02LogP2_exact : (q11EdgeS003G036082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G036082P02LogP2 := by
  have hBridge1 : q11EdgeS003G036082P02LogP2 = N3.frac (666995371348678197735877188381562135368783681) (17261858866049076917410217696088373626722791544641) := rfl
  have hBridge2 : q11EdgeS003G036082P02LogP1 = N3.frac (25826253529086989851041) (4154739325884245763316129) := rfl
  have hBridge3 : q11EdgeS003G036082P02LogY = N3.frac (-160705486929) (2038317768623) := rfl
  have hInt4 : (2038317768623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2038317768623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4154739325884245763316129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-160705486929 : Int) * (-160705486929 : Int) * (4154739325884245763316129 : Int) = (25826253529086989851041 : Int) * 2038317768623 * 2038317768623 := rfl
  have hBridge8 : (q11EdgeS003G036082P02LogY * q11EdgeS003G036082P02LogY) = N3.frac (25826253529086989851041) (4154739325884245763316129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P02LogY ^ 2) = (q11EdgeS003G036082P02LogY * q11EdgeS003G036082P02LogY) := pow_two q11EdgeS003G036082P02LogY
  have hBridge10 : (q11EdgeS003G036082P02LogY ^ 2) = N3.frac (25826253529086989851041) (4154739325884245763316129) := hBridge9.trans hBridge8
  have hInt11 : (4154739325884245763316129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4154739325884245763316129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17261858866049076917410217696088373626722791544641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25826253529086989851041 : Int) * (25826253529086989851041 : Int) * (17261858866049076917410217696088373626722791544641 : Int) = (666995371348678197735877188381562135368783681 : Int) * 4154739325884245763316129 * 4154739325884245763316129 := rfl
  have hBridge15 : (q11EdgeS003G036082P02LogP1 * (q11EdgeS003G036082P02LogY ^ 2)) = N3.frac (666995371348678197735877188381562135368783681) (17261858866049076917410217696088373626722791544641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17261858866049076917410217696088373626722791544641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17261858866049076917410217696088373626722791544641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (666995371348678197735877188381562135368783681 : Int) * 17261858866049076917410217696088373626722791544641 = (666995371348678197735877188381562135368783681 : Int) * 17261858866049076917410217696088373626722791544641 := rfl
  have hBridge19 : (q11EdgeS003G036082P02LogP1 * (q11EdgeS003G036082P02LogY ^ 2)) = q11EdgeS003G036082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P02LogY ^ 2) 1 q11EdgeS003G036082P02LogP1 q11EdgeS003G036082P02LogP2 q11EdgeS003G036082P02LogP1_exact hBridge19
theorem q11EdgeS003G036082P02LogP3_exact : (q11EdgeS003G036082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G036082P02LogP3 := by
  have hBridge1 : q11EdgeS003G036082P02LogP3 = N3.frac (17225991563178487621760216042043205197179607243890476619011541661921) (71718523868637732817978863614495579149735793667334749172448278974298814689) := rfl
  have hBridge2 : q11EdgeS003G036082P02LogP2 = N3.frac (666995371348678197735877188381562135368783681) (17261858866049076917410217696088373626722791544641) := rfl
  have hBridge3 : q11EdgeS003G036082P02LogY = N3.frac (-160705486929) (2038317768623) := rfl
  have hInt4 : (2038317768623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2038317768623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4154739325884245763316129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-160705486929 : Int) * (-160705486929 : Int) * (4154739325884245763316129 : Int) = (25826253529086989851041 : Int) * 2038317768623 * 2038317768623 := rfl
  have hBridge8 : (q11EdgeS003G036082P02LogY * q11EdgeS003G036082P02LogY) = N3.frac (25826253529086989851041) (4154739325884245763316129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P02LogY ^ 2) = (q11EdgeS003G036082P02LogY * q11EdgeS003G036082P02LogY) := pow_two q11EdgeS003G036082P02LogY
  have hBridge10 : (q11EdgeS003G036082P02LogY ^ 2) = N3.frac (25826253529086989851041) (4154739325884245763316129) := hBridge9.trans hBridge8
  have hInt11 : (17261858866049076917410217696088373626722791544641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4154739325884245763316129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (71718523868637732817978863614495579149735793667334749172448278974298814689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (666995371348678197735877188381562135368783681 : Int) * (25826253529086989851041 : Int) * (71718523868637732817978863614495579149735793667334749172448278974298814689 : Int) = (17225991563178487621760216042043205197179607243890476619011541661921 : Int) * 17261858866049076917410217696088373626722791544641 * 4154739325884245763316129 := rfl
  have hBridge15 : (q11EdgeS003G036082P02LogP2 * (q11EdgeS003G036082P02LogY ^ 2)) = N3.frac (17225991563178487621760216042043205197179607243890476619011541661921) (71718523868637732817978863614495579149735793667334749172448278974298814689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (71718523868637732817978863614495579149735793667334749172448278974298814689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (71718523868637732817978863614495579149735793667334749172448278974298814689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17225991563178487621760216042043205197179607243890476619011541661921 : Int) * 71718523868637732817978863614495579149735793667334749172448278974298814689 = (17225991563178487621760216042043205197179607243890476619011541661921 : Int) * 71718523868637732817978863614495579149735793667334749172448278974298814689 := rfl
  have hBridge19 : (q11EdgeS003G036082P02LogP2 * (q11EdgeS003G036082P02LogY ^ 2)) = q11EdgeS003G036082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P02LogY ^ 2) 2 q11EdgeS003G036082P02LogP2 q11EdgeS003G036082P02LogP3 q11EdgeS003G036082P02LogP2_exact hBridge19
theorem q11EdgeS003G036082P02LogP4_exact : (q11EdgeS003G036082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G036082P02LogP4 := by
  have hBridge1 : q11EdgeS003G036082P02LogP4 = N3.frac (444882825400561128838482016126333324137848289442749236538707733456324058487039273371909761) (297971771511397123599829440736248860944744786730733541386591881357755963630078559693536522695818881) := rfl
  have hBridge2 : q11EdgeS003G036082P02LogP3 = N3.frac (17225991563178487621760216042043205197179607243890476619011541661921) (71718523868637732817978863614495579149735793667334749172448278974298814689) := rfl
  have hBridge3 : q11EdgeS003G036082P02LogY = N3.frac (-160705486929) (2038317768623) := rfl
  have hInt4 : (2038317768623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2038317768623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4154739325884245763316129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-160705486929 : Int) * (-160705486929 : Int) * (4154739325884245763316129 : Int) = (25826253529086989851041 : Int) * 2038317768623 * 2038317768623 := rfl
  have hBridge8 : (q11EdgeS003G036082P02LogY * q11EdgeS003G036082P02LogY) = N3.frac (25826253529086989851041) (4154739325884245763316129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P02LogY ^ 2) = (q11EdgeS003G036082P02LogY * q11EdgeS003G036082P02LogY) := pow_two q11EdgeS003G036082P02LogY
  have hBridge10 : (q11EdgeS003G036082P02LogY ^ 2) = N3.frac (25826253529086989851041) (4154739325884245763316129) := hBridge9.trans hBridge8
  have hInt11 : (71718523868637732817978863614495579149735793667334749172448278974298814689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4154739325884245763316129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (297971771511397123599829440736248860944744786730733541386591881357755963630078559693536522695818881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17225991563178487621760216042043205197179607243890476619011541661921 : Int) * (25826253529086989851041 : Int) * (297971771511397123599829440736248860944744786730733541386591881357755963630078559693536522695818881 : Int) = (444882825400561128838482016126333324137848289442749236538707733456324058487039273371909761 : Int) * 71718523868637732817978863614495579149735793667334749172448278974298814689 * 4154739325884245763316129 := rfl
  have hBridge15 : (q11EdgeS003G036082P02LogP3 * (q11EdgeS003G036082P02LogY ^ 2)) = N3.frac (444882825400561128838482016126333324137848289442749236538707733456324058487039273371909761) (297971771511397123599829440736248860944744786730733541386591881357755963630078559693536522695818881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (297971771511397123599829440736248860944744786730733541386591881357755963630078559693536522695818881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (297971771511397123599829440736248860944744786730733541386591881357755963630078559693536522695818881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (444882825400561128838482016126333324137848289442749236538707733456324058487039273371909761 : Int) * 297971771511397123599829440736248860944744786730733541386591881357755963630078559693536522695818881 = (444882825400561128838482016126333324137848289442749236538707733456324058487039273371909761 : Int) * 297971771511397123599829440736248860944744786730733541386591881357755963630078559693536522695818881 := rfl
  have hBridge19 : (q11EdgeS003G036082P02LogP3 * (q11EdgeS003G036082P02LogY ^ 2)) = q11EdgeS003G036082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P02LogY ^ 2) 3 q11EdgeS003G036082P02LogP3 q11EdgeS003G036082P02LogP4 q11EdgeS003G036082P02LogP3_exact hBridge19
theorem q11EdgeS003G036082P02LogP5_exact : (q11EdgeS003G036082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G036082P02LogP5 := by
  have hBridge1 : q11EdgeS003G036082P02LogP5 = N3.frac (11489656639531432982957363863741225282276792363391681706068737755259999243032500796610092312715535876903083911201) (1237995037101796591658851471629313047333765954593393201439979297740282175652953447687721239960639071645084515722957730031649) := rfl
  have hBridge2 : q11EdgeS003G036082P02LogP4 = N3.frac (444882825400561128838482016126333324137848289442749236538707733456324058487039273371909761) (297971771511397123599829440736248860944744786730733541386591881357755963630078559693536522695818881) := rfl
  have hBridge3 : q11EdgeS003G036082P02LogY = N3.frac (-160705486929) (2038317768623) := rfl
  have hInt4 : (2038317768623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2038317768623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4154739325884245763316129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-160705486929 : Int) * (-160705486929 : Int) * (4154739325884245763316129 : Int) = (25826253529086989851041 : Int) * 2038317768623 * 2038317768623 := rfl
  have hBridge8 : (q11EdgeS003G036082P02LogY * q11EdgeS003G036082P02LogY) = N3.frac (25826253529086989851041) (4154739325884245763316129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P02LogY ^ 2) = (q11EdgeS003G036082P02LogY * q11EdgeS003G036082P02LogY) := pow_two q11EdgeS003G036082P02LogY
  have hBridge10 : (q11EdgeS003G036082P02LogY ^ 2) = N3.frac (25826253529086989851041) (4154739325884245763316129) := hBridge9.trans hBridge8
  have hInt11 : (297971771511397123599829440736248860944744786730733541386591881357755963630078559693536522695818881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4154739325884245763316129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1237995037101796591658851471629313047333765954593393201439979297740282175652953447687721239960639071645084515722957730031649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (444882825400561128838482016126333324137848289442749236538707733456324058487039273371909761 : Int) * (25826253529086989851041 : Int) * (1237995037101796591658851471629313047333765954593393201439979297740282175652953447687721239960639071645084515722957730031649 : Int) = (11489656639531432982957363863741225282276792363391681706068737755259999243032500796610092312715535876903083911201 : Int) * 297971771511397123599829440736248860944744786730733541386591881357755963630078559693536522695818881 * 4154739325884245763316129 := rfl
  have hBridge15 : (q11EdgeS003G036082P02LogP4 * (q11EdgeS003G036082P02LogY ^ 2)) = N3.frac (11489656639531432982957363863741225282276792363391681706068737755259999243032500796610092312715535876903083911201) (1237995037101796591658851471629313047333765954593393201439979297740282175652953447687721239960639071645084515722957730031649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1237995037101796591658851471629313047333765954593393201439979297740282175652953447687721239960639071645084515722957730031649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1237995037101796591658851471629313047333765954593393201439979297740282175652953447687721239960639071645084515722957730031649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11489656639531432982957363863741225282276792363391681706068737755259999243032500796610092312715535876903083911201 : Int) * 1237995037101796591658851471629313047333765954593393201439979297740282175652953447687721239960639071645084515722957730031649 = (11489656639531432982957363863741225282276792363391681706068737755259999243032500796610092312715535876903083911201 : Int) * 1237995037101796591658851471629313047333765954593393201439979297740282175652953447687721239960639071645084515722957730031649 := rfl
  have hBridge19 : (q11EdgeS003G036082P02LogP4 * (q11EdgeS003G036082P02LogY ^ 2)) = q11EdgeS003G036082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P02LogY ^ 2) 4 q11EdgeS003G036082P02LogP4 q11EdgeS003G036082P02LogP5 q11EdgeS003G036082P02LogP4_exact hBridge19
theorem q11EdgeS003G036082P02LogP6_exact : (q11EdgeS003G036082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G036082P02LogP6 := by
  have hBridge1 : q11EdgeS003G036082P02LogP6 = N3.frac (296734785334696435502114691329708629963345915338120751415625207901508498005942412408523877829704205782034764108776239460157898661410241) (5143546665896360194079654762458563150452239637475539215733763039133395983994462445163389263763330777119698094164689578160246772376491388390362166721) := rfl
  have hBridge2 : q11EdgeS003G036082P02LogP5 = N3.frac (11489656639531432982957363863741225282276792363391681706068737755259999243032500796610092312715535876903083911201) (1237995037101796591658851471629313047333765954593393201439979297740282175652953447687721239960639071645084515722957730031649) := rfl
  have hBridge3 : q11EdgeS003G036082P02LogY = N3.frac (-160705486929) (2038317768623) := rfl
  have hInt4 : (2038317768623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2038317768623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4154739325884245763316129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-160705486929 : Int) * (-160705486929 : Int) * (4154739325884245763316129 : Int) = (25826253529086989851041 : Int) * 2038317768623 * 2038317768623 := rfl
  have hBridge8 : (q11EdgeS003G036082P02LogY * q11EdgeS003G036082P02LogY) = N3.frac (25826253529086989851041) (4154739325884245763316129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P02LogY ^ 2) = (q11EdgeS003G036082P02LogY * q11EdgeS003G036082P02LogY) := pow_two q11EdgeS003G036082P02LogY
  have hBridge10 : (q11EdgeS003G036082P02LogY ^ 2) = N3.frac (25826253529086989851041) (4154739325884245763316129) := hBridge9.trans hBridge8
  have hInt11 : (1237995037101796591658851471629313047333765954593393201439979297740282175652953447687721239960639071645084515722957730031649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4154739325884245763316129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5143546665896360194079654762458563150452239637475539215733763039133395983994462445163389263763330777119698094164689578160246772376491388390362166721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11489656639531432982957363863741225282276792363391681706068737755259999243032500796610092312715535876903083911201 : Int) * (25826253529086989851041 : Int) * (5143546665896360194079654762458563150452239637475539215733763039133395983994462445163389263763330777119698094164689578160246772376491388390362166721 : Int) = (296734785334696435502114691329708629963345915338120751415625207901508498005942412408523877829704205782034764108776239460157898661410241 : Int) * 1237995037101796591658851471629313047333765954593393201439979297740282175652953447687721239960639071645084515722957730031649 * 4154739325884245763316129 := rfl
  have hBridge15 : (q11EdgeS003G036082P02LogP5 * (q11EdgeS003G036082P02LogY ^ 2)) = N3.frac (296734785334696435502114691329708629963345915338120751415625207901508498005942412408523877829704205782034764108776239460157898661410241) (5143546665896360194079654762458563150452239637475539215733763039133395983994462445163389263763330777119698094164689578160246772376491388390362166721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5143546665896360194079654762458563150452239637475539215733763039133395983994462445163389263763330777119698094164689578160246772376491388390362166721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5143546665896360194079654762458563150452239637475539215733763039133395983994462445163389263763330777119698094164689578160246772376491388390362166721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (296734785334696435502114691329708629963345915338120751415625207901508498005942412408523877829704205782034764108776239460157898661410241 : Int) * 5143546665896360194079654762458563150452239637475539215733763039133395983994462445163389263763330777119698094164689578160246772376491388390362166721 = (296734785334696435502114691329708629963345915338120751415625207901508498005942412408523877829704205782034764108776239460157898661410241 : Int) * 5143546665896360194079654762458563150452239637475539215733763039133395983994462445163389263763330777119698094164689578160246772376491388390362166721 := rfl
  have hBridge19 : (q11EdgeS003G036082P02LogP5 * (q11EdgeS003G036082P02LogY ^ 2)) = q11EdgeS003G036082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P02LogY ^ 2) 5 q11EdgeS003G036082P02LogP5 q11EdgeS003G036082P02LogP6 q11EdgeS003G036082P02LogP5_exact hBridge19
def q11EdgeS003G036082P02LogPositive : QI := ⟨((675255160033 : Rat) / 549755813888), ((337627580017 : Rat) / 274877906944)⟩
theorem q11EdgeS003G036082P02LogPositive_exact : logPos q11EdgeS003G036082P02LogArgument q11EdgeS003G036082P02LogK = q11EdgeS003G036082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G036082P02LogArgument q11EdgeS003G036082P02LogK q11EdgeS003G036082P02LogDown q11EdgeS003G036082P02LogUp q11EdgeS003G036082P02LogY q11EdgeS003G036082P02LogH0 q11EdgeS003G036082P02LogP6 q11EdgeS003G036082P02LogPositive
    q11EdgeS003G036082P02LogDown_exact q11EdgeS003G036082P02LogUp_exact q11EdgeS003G036082P02LogY_exact q11EdgeS003G036082P02LogH0_exact q11EdgeS003G036082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082P02LogDown = N3.frac (938806140847) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G036082P02LogUp = N3.frac (58675383803) (68719476736) := rfl
  have hBridge6 : q11EdgeS003G036082P02LogY = N3.frac (-160705486929) (2038317768623) := rfl
  have hBridge7 : q11EdgeS003G036082P02LogH0 = N3.frac (477619377546995241842213770877617872655459918821842738915473146357849282155674784243675781240249465649274008564581673891762828) (476628089284191687788657816577285523223499892518456382554392029630008637626387077359772677384846042583357538553338726062184865) := rfl
  have hBridge8 : q11EdgeS003G036082P02LogP6 = N3.frac (296734785334696435502114691329708629963345915338120751415625207901508498005942412408523877829704205782034764108776239460157898661410241) (5143546665896360194079654762458563150452239637475539215733763039133395983994462445163389263763330777119698094164689578160246772376491388390362166721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (938806140847 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 938806140846 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G036082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2038317768623 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2038317768622 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-160705486929 : Int) * 1 < (0 : Int) * 2038317768623 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 160705486928 rfl
  have hBridge16 : q11EdgeS003G036082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G036082P02LogY) = N3.frac (160705486929) (2038317768623) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-160705486929) (2038317768623))
  have hInt18 : (2038317768623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (476628089284191687788657816577285523223499892518456382554392029630008637626387077359772677384846042583357538553338726062184865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (971519503412797618361581277893899846923285347034700345532620826763815306526833506669254325949601840552901376459447087573766109566922490895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-160705486929 : Int) * (477619377546995241842213770877617872655459918821842738915473146357849282155674784243675781240249465649274008564581673891762828 : Int) * (971519503412797618361581277893899846923285347034700345532620826763815306526833506669254325949601840552901376459447087573766109566922490895 : Int) = (-76756054635415759921099079036196819892688800504707049358474129357861851770020826982446933413018773910598638681714814245965631715922075212 : Int) * 2038317768623 * 476628089284191687788657816577285523223499892518456382554392029630008637626387077359772677384846042583357538553338726062184865 := rfl
  have hBridge22 : (q11EdgeS003G036082P02LogY * q11EdgeS003G036082P02LogH0) = N3.frac (-76756054635415759921099079036196819892688800504707049358474129357861851770020826982446933413018773910598638681714814245965631715922075212) (971519503412797618361581277893899846923285347034700345532620826763815306526833506669254325949601840552901376459447087573766109566922490895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (971519503412797618361581277893899846923285347034700345532620826763815306526833506669254325949601840552901376459447087573766109566922490895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (971519503412797618361581277893899846923285347034700345532620826763815306526833506669254325949601840552901376459447087573766109566922490895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-76756054635415759921099079036196819892688800504707049358474129357861851770020826982446933413018773910598638681714814245965631715922075212 : Int) * (971519503412797618361581277893899846923285347034700345532620826763815306526833506669254325949601840552901376459447087573766109566922490895 : Int) = (-153512109270831519842198158072393639785377601009414098716948258715723703540041653964893866826037547821197277363429628491931263431844150424 : Int) * 1 * 971519503412797618361581277893899846923285347034700345532620826763815306526833506669254325949601840552901376459447087573766109566922490895 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G036082P02LogY * q11EdgeS003G036082P02LogH0)) = N3.frac (-153512109270831519842198158072393639785377601009414098716948258715723703540041653964893866826037547821197277363429628491931263431844150424) (971519503412797618361581277893899846923285347034700345532620826763815306526833506669254325949601840552901376459447087573766109566922490895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2038317768623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5143546665896360194079654762458563150452239637475539215733763039133395983994462445163389263763330777119698094164689578160246772376491388390362166721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10484182562838140202973921110536733550328542131192015542958175291569414729735862113613812102766027181188883562277195798033057354593487721645618259349588228595183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (160705486929 : Int) * (296734785334696435502114691329708629963345915338120751415625207901508498005942412408523877829704205782034764108776239460157898661410241 : Int) * (10484182562838140202973921110536733550328542131192015542958175291569414729735862113613812102766027181188883562277195798033057354593487721645618259349588228595183 : Int) = (47686908165984678905767984079345359861952984746475905032047415094778781445676400921644761456745922130241114006506538284750179199607370081732239889 : Int) * 2038317768623 * 5143546665896360194079654762458563150452239637475539215733763039133395983994462445163389263763330777119698094164689578160246772376491388390362166721 := rfl
  have hBridge32 : ((-q11EdgeS003G036082P02LogY) * q11EdgeS003G036082P02LogP6) = N3.frac (47686908165984678905767984079345359861952984746475905032047415094778781445676400921644761456745922130241114006506538284750179199607370081732239889) (10484182562838140202973921110536733550328542131192015542958175291569414729735862113613812102766027181188883562277195798033057354593487721645618259349588228595183) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2038317768623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2038317768623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4154739325884245763316129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-160705486929 : Int) * (-160705486929 : Int) * (4154739325884245763316129 : Int) = (25826253529086989851041 : Int) * 2038317768623 * 2038317768623 := rfl
  have hBridge37 : (q11EdgeS003G036082P02LogY * q11EdgeS003G036082P02LogY) = N3.frac (25826253529086989851041) (4154739325884245763316129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G036082P02LogY ^ 2) = (q11EdgeS003G036082P02LogY * q11EdgeS003G036082P02LogY) := pow_two q11EdgeS003G036082P02LogY
  have hBridge39 : (q11EdgeS003G036082P02LogY ^ 2) = N3.frac (25826253529086989851041) (4154739325884245763316129) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4154739325884245763316129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4154739325884245763316129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4154739325884245763316129 - (25826253529086989851041 : Int) * 1) * (4154739325884245763316129 : Int) = (4128913072355158773465088 : Int) * 1 * 4154739325884245763316129 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G036082P02LogY ^ 2)) = N3.frac (4128913072355158773465088) (4154739325884245763316129) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (10484182562838140202973921110536733550328542131192015542958175291569414729735862113613812102766027181188883562277195798033057354593487721645618259349588228595183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4154739325884245763316129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (10419011890101538633176885034608988059079149240906261390286065539398132037202824791160783844134419422943187029264318631293682496928166693494664844308136933195776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4128913072355158773465088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (47686908165984678905767984079345359861952984746475905032047415094778781445676400921644761456745922130241114006506538284750179199607370081732239889 : Int) * 4154739325884245763316129 * (10419011890101538633176885034608988059079149240906261390286065539398132037202824791160783844134419422943187029264318631293682496928166693494664844308136933195776 : Int) = (47686908165984678905767984079345359861952984746475905032047415094778781445676400921644761456745922130241114006506538284750179199607370081732239889 : Int) * 10484182562838140202973921110536733550328542131192015542958175291569414729735862113613812102766027181188883562277195798033057354593487721645618259349588228595183 * (4128913072355158773465088 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G036082P02LogY) * q11EdgeS003G036082P02LogP6) / ((1 : Rat) - (q11EdgeS003G036082P02LogY ^ 2))) = N3.frac (47686908165984678905767984079345359861952984746475905032047415094778781445676400921644761456745922130241114006506538284750179199607370081732239889) (10419011890101538633176885034608988059079149240906261390286065539398132037202824791160783844134419422943187029264318631293682496928166693494664844308136933195776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (10419011890101538633176885034608988059079149240906261390286065539398132037202824791160783844134419422943187029264318631293682496928166693494664844308136933195776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (5209505945050769316588442517304494029539574620453130695143032769699066018601412395580391922067209711471593514632159315646841248464083346747332422154068466597888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (47686908165984678905767984079345359861952984746475905032047415094778781445676400921644761456745922130241114006506538284750179199607370081732239889 : Int) * (5209505945050769316588442517304494029539574620453130695143032769699066018601412395580391922067209711471593514632159315646841248464083346747332422154068466597888 : Int) = (47686908165984678905767984079345359861952984746475905032047415094778781445676400921644761456745922130241114006506538284750179199607370081732239889 : Int) * 1 * 10419011890101538633176885034608988059079149240906261390286065539398132037202824791160783844134419422943187029264318631293682496928166693494664844308136933195776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G036082P02LogY) * q11EdgeS003G036082P02LogP6) / ((1 : Rat) - (q11EdgeS003G036082P02LogY ^ 2)))) = N3.frac (47686908165984678905767984079345359861952984746475905032047415094778781445676400921644761456745922130241114006506538284750179199607370081732239889) (5209505945050769316588442517304494029539574620453130695143032769699066018601412395580391922067209711471593514632159315646841248464083346747332422154068466597888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G036082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G036082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G036082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G036082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((58675383803 : Int) * 1099511627776 - (938806140847 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G036082P02LogUp - q11EdgeS003G036082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (938806140847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (938806140847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (938806140847 : Int) = (1 : Int) * 1099511627776 * (938806140847 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G036082P02LogUp - q11EdgeS003G036082P02LogDown) / q11EdgeS003G036082P02LogDown) = N3.frac (1) (938806140847) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (971519503412797618361581277893899846923285347034700345532620826763815306526833506669254325949601840552901376459447087573766109566922490895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (5209505945050769316588442517304494029539574620453130695143032769699066018601412395580391922067209711471593514632159315646841248464083346747332422154068466597888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2005659788844546186886550369162230201372736228874455317630067616334140417161543772298450889995875738916563503133381336524033880658672088497722982529316359640186880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-153512109270831519842198158072393639785377601009414098716948258715723703540041653964893866826037547821197277363429628491931263431844150424 : Int) * 5209505945050769316588442517304494029539574620453130695143032769699066018601412395580391922067209711471593514632159315646841248464083346747332422154068466597888 - (47686908165984678905767984079345359861952984746475905032047415094778781445676400921644761456745922130241114006506538284750179199607370081732239889 : Int) * 971519503412797618361581277893899846923285347034700345532620826763815306526833506669254325949601840552901376459447087573766109566922490895) * (2005659788844546186886550369162230201372736228874455317630067616334140417161543772298450889995875738916563503133381336524033880658672088497722982529316359640186880 : Int) = (-316919077366593270973017123717809302165732787205808038154224825126671405105192329123869771341228215602236855113603986475312495702569529183610252620883867904555921 : Int) * 971519503412797618361581277893899846923285347034700345532620826763815306526833506669254325949601840552901376459447087573766109566922490895 * 5209505945050769316588442517304494029539574620453130695143032769699066018601412395580391922067209711471593514632159315646841248464083346747332422154068466597888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G036082P02LogY * q11EdgeS003G036082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G036082P02LogY) * q11EdgeS003G036082P02LogP6) / ((1 : Rat) - (q11EdgeS003G036082P02LogY ^ 2))))) = N3.frac (-316919077366593270973017123717809302165732787205808038154224825126671405105192329123869771341228215602236855113603986475312495702569529183610252620883867904555921) (2005659788844546186886550369162230201372736228874455317630067616334140417161543772298450889995875738916563503133381336524033880658672088497722982529316359640186880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G036082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2005659788844546186886550369162230201372736228874455317630067616334140417161543772298450889995875738916563503133381336524033880658672088497722982529316359640186880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (191274622806982630432753598133299846780084250342793971789366494782842675892023446302266205787265371219307279885614522602465999666087349748394296887332569088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-316919077366593270973017123717809302165732787205808038154224825126671405105192329123869771341228215602236855113603986475312495702569529183610252620883867904555921 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 2005659788844546186886550369162230201372736228874455317630067616334140417161543772298450889995875738916563503133381336524033880658672088497722982529316359640186880) * (191274622806982630432753598133299846780084250342793971789366494782842675892023446302266205787265371219307279885614522602465999666087349748394296887332569088000000000000000000000 : Int) = (234939172576285515476885052868459917039066012859859135475007219578877428416786843262013349829018182588164041597851009969131374407412241107466390573337949793341355193558291112767 : Int) * 2005659788844546186886550369162230201372736228874455317630067616334140417161543772298450889995875738916563503133381336524033880658672088497722982529316359640186880 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G036082P02LogY * q11EdgeS003G036082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G036082P02LogY) * q11EdgeS003G036082P02LogP6) / ((1 : Rat) - (q11EdgeS003G036082P02LogY ^ 2))))) + ((q11EdgeS003G036082P02LogK : Rat) * L2.lo)) = N3.frac (234939172576285515476885052868459917039066012859859135475007219578877428416786843262013349829018182588164041597851009969131374407412241107466390573337949793341355193558291112767) (191274622806982630432753598133299846780084250342793971789366494782842675892023446302266205787265371219307279885614522602465999666087349748394296887332569088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (971519503412797618361581277893899846923285347034700345532620826763815306526833506669254325949601840552901376459447087573766109566922490895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5209505945050769316588442517304494029539574620453130695143032769699066018601412395580391922067209711471593514632159315646841248464083346747332422154068466597888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2005659788844546186886550369162230201372736228874455317630067616334140417161543772298450889995875738916563503133381336524033880658672088497722982529316359640186880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-153512109270831519842198158072393639785377601009414098716948258715723703540041653964893866826037547821197277363429628491931263431844150424 : Int) * 5209505945050769316588442517304494029539574620453130695143032769699066018601412395580391922067209711471593514632159315646841248464083346747332422154068466597888 + (47686908165984678905767984079345359861952984746475905032047415094778781445676400921644761456745922130241114006506538284750179199607370081732239889 : Int) * 971519503412797618361581277893899846923285347034700345532620826763815306526833506669254325949601840552901376459447087573766109566922490895) * (2005659788844546186886550369162230201372736228874455317630067616334140417161543772298450889995875738916563503133381336524033880658672088497722982529316359640186880 : Int) = (-316919077366556552053729315515051860817991691278714334355970038679796728595569349462156600512518549135915160753563700817527485668090271545626554945920934079841391 : Int) * 971519503412797618361581277893899846923285347034700345532620826763815306526833506669254325949601840552901376459447087573766109566922490895 * 5209505945050769316588442517304494029539574620453130695143032769699066018601412395580391922067209711471593514632159315646841248464083346747332422154068466597888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G036082P02LogY * q11EdgeS003G036082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G036082P02LogY) * q11EdgeS003G036082P02LogP6) / ((1 : Rat) - (q11EdgeS003G036082P02LogY ^ 2))))) = N3.frac (-316919077366556552053729315515051860817991691278714334355970038679796728595569349462156600512518549135915160753563700817527485668090271545626554945920934079841391) (2005659788844546186886550369162230201372736228874455317630067616334140417161543772298450889995875738916563503133381336524033880658672088497722982529316359640186880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2005659788844546186886550369162230201372736228874455317630067616334140417161543772298450889995875738916563503133381336524033880658672088497722982529316359640186880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (938806140847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2005659788844546186886550369162230201372736228874455317630067616334140417161543772298450889995875738916563503133381336524033880658672088497722982529316359640186880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-316919077366556552053729315515051860817991691278714334355970038679796728595569349462156600512518549135915160753563700817527485668090271545626554945920934079841391 : Int) * 938806140847 + (1 : Int) * 2005659788844546186886550369162230201372736228874455317630067616334140417161543772298450889995875738916563503133381336524033880658672088497722982529316359640186880) * (2005659788844546186886550369162230201372736228874455317630067616334140417161543772298450889995875738916563503133381336524033880658672088497722982529316359640186880 : Int) = (-316919077364420158072502242921782264303994795227291656961338333816450805445684386514205514300636849183961207960272888416986450398267923550417295517179362101642351 : Int) * 2005659788844546186886550369162230201372736228874455317630067616334140417161543772298450889995875738916563503133381336524033880658672088497722982529316359640186880 * 938806140847 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G036082P02LogY * q11EdgeS003G036082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G036082P02LogY) * q11EdgeS003G036082P02LogP6) / ((1 : Rat) - (q11EdgeS003G036082P02LogY ^ 2))))) + ((q11EdgeS003G036082P02LogUp - q11EdgeS003G036082P02LogDown) / q11EdgeS003G036082P02LogDown)) = N3.frac (-316919077364420158072502242921782264303994795227291656961338333816450805445684386514205514300636849183961207960272888416986450398267923550417295517179362101642351) (2005659788844546186886550369162230201372736228874455317630067616334140417161543772298450889995875738916563503133381336524033880658672088497722982529316359640186880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G036082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2005659788844546186886550369162230201372736228874455317630067616334140417161543772298450889995875738916563503133381336524033880658672088497722982529316359640186880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (191274622806982630432753598133299846780084250342793971789366494782842675892023446302266205787265371219307279885614522602465999666087349748394296887332569088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-316919077364420158072502242921782264303994795227291656961338333816450805445684386514205514300636849183961207960272888416986450398267923550417295517179362101642351 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 2005659788844546186886550369162230201372736228874455317630067616334140417161543772298450889995875738916563503133381336524033880658672088497722982529316359640186880) * (191274622806982630432753598133299846780084250342793971789366494782842675892023446302266205787265371219307279885614522602465999666087349748394296887332569088000000000000000000000 : Int) = (234939172576492759673254815324754561417300026676391350745586744932115487488782395119230426881603255483488038040009027083404366761859450304152279327707861938947302303263132032193 : Int) * 2005659788844546186886550369162230201372736228874455317630067616334140417161543772298450889995875738916563503133381336524033880658672088497722982529316359640186880 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G036082P02LogY * q11EdgeS003G036082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G036082P02LogY) * q11EdgeS003G036082P02LogP6) / ((1 : Rat) - (q11EdgeS003G036082P02LogY ^ 2))))) + ((q11EdgeS003G036082P02LogUp - q11EdgeS003G036082P02LogDown) / q11EdgeS003G036082P02LogDown)) + ((q11EdgeS003G036082P02LogK : Rat) * L2.hi)) = N3.frac (234939172576492759673254815324754561417300026676391350745586744932115487488782395119230426881603255483488038040009027083404366761859450304152279327707861938947302303263132032193) (191274622806982630432753598133299846780084250342793971789366494782842675892023446302266205787265371219307279885614522602465999666087349748394296887332569088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (191274622806982630432753598133299846780084250342793971789366494782842675892023446302266205787265371219307279885614522602465999666087349748394296887332569088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1350510320066 : Int) * 191274622806982630432753598133299846780084250342793971789366494782842675892023446302266205787265371219307279885614522602465999666087349748394296887332569088000000000000000000000 ≤ (234939172576285515476885052868459917039066012859859135475007219578877428416786843262013349829018182588164041597851009969131374407412241107466390573337949793341355193558291112767 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 136731092280471476728265186113049537369509958236575359969997161065734076586978178651135225148446771439027165731092497555664785320885587621655663010378535079068210939318545416192 rfl
  have hInt115 : (234939172576285515476885052868459917039066012859859135475007219578877428416786843262013349829018182588164041597851009969131374407412241107466390573337949793341355193558291112767 : Int) * 1099511627776 < ((1350510320066 : Int)+1) * 191274622806982630432753598133299846780084250342793971789366494782842675892023446302266205787265371219307279885614522602465999666087349748394296887332569088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54543530526511153704488412020250309410574292106218611819369333717108599305045267651130980638818599780280114154522025046801214345201762126738633876954034008931789060681454583807 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G036082P02LogY * q11EdgeS003G036082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G036082P02LogY) * q11EdgeS003G036082P02LogP6) / ((1 : Rat) - (q11EdgeS003G036082P02LogY ^ 2))))) + ((q11EdgeS003G036082P02LogK : Rat) * L2.lo))) = N3.frac (1350510320066) 1099511627776 := root129_rdn_cert (1350510320066 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (191274622806982630432753598133299846780084250342793971789366494782842675892023446302266205787265371219307279885614522602465999666087349748394296887332569088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1350510320068 : Int)-1) * 191274622806982630432753598133299846780084250342793971789366494782842675892023446302266205787265371219307279885614522602465999666087349748394296887332569088000000000000000000000 < (234939172576492759673254815324754561417300026676391350745586744932115487488782395119230426881603255483488038040009027083404366761859450304152279327707861938947302303263132032193 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 173323873171135354602488085762877646254835939591919592176870388967564599855123055821498867218485987250513913368242001425852522163297126759776502576353598448800297164532264992767 rfl
  have hInt119 : (234939172576492759673254815324754561417300026676391350745586744932115487488782395119230426881603255483488038040009027083404366761859450304152279327707861938947302303263132032193 : Int) * 1099511627776 ≤ (1350510320068 : Int) * 191274622806982630432753598133299846780084250342793971789366494782842675892023446302266205787265371219307279885614522602465999666087349748394296887332569088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17950749635847275830265512370422200525248310750874379612496105815278076036900390480767338568779383968793366517372521176613477502790222988617794310978970639199702835467735007232 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G036082P02LogY * q11EdgeS003G036082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G036082P02LogY) * q11EdgeS003G036082P02LogP6) / ((1 : Rat) - (q11EdgeS003G036082P02LogY ^ 2))))) + ((q11EdgeS003G036082P02LogUp - q11EdgeS003G036082P02LogDown) / q11EdgeS003G036082P02LogDown)) + ((q11EdgeS003G036082P02LogK : Rat) * L2.hi))) = N3.frac (1350510320068) 1099511627776 := root129_rup_cert (1350510320068 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G036082P02LogPositive.lo = N3.frac (675255160033) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G036082P02LogPositive.hi = N3.frac (337627580017) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1350510320066 : Int) * 549755813888 = (675255160033 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G036082P02LogY * q11EdgeS003G036082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G036082P02LogY) * q11EdgeS003G036082P02LogP6) / ((1 : Rat) - (q11EdgeS003G036082P02LogY ^ 2))))) + ((q11EdgeS003G036082P02LogK : Rat) * L2.lo))) = q11EdgeS003G036082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1350510320068 : Int) * 274877906944 = (337627580017 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G036082P02LogY * q11EdgeS003G036082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G036082P02LogY) * q11EdgeS003G036082P02LogP6) / ((1 : Rat) - (q11EdgeS003G036082P02LogY ^ 2))))) + ((q11EdgeS003G036082P02LogUp - q11EdgeS003G036082P02LogDown) / q11EdgeS003G036082P02LogDown)) + ((q11EdgeS003G036082P02LogK : Rat) * L2.hi))) = q11EdgeS003G036082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G036082P02LogValue : QI := ⟨((675255160033 : Rat) / 549755813888), ((337627580017 : Rat) / 274877906944)⟩
theorem q11EdgeS003G036082P02LogValue_exact : logI q11EdgeS003G036082P02LogArgument = q11EdgeS003G036082P02LogValue := by
  refine q11LogI082_exact q11EdgeS003G036082P02LogArgument q11EdgeS003G036082P02LogK q11EdgeS003G036082P02LogPositive q11EdgeS003G036082P02LogValue q11EdgeS003G036082P02LogK_exact q11EdgeS003G036082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082P02LogArgument = N3.frac (23064950512424994699617621298095024300201) (6753306188322459053755329023280025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6753306188322459053755329023280025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6753306188322459053755329023280024999999 rfl
  have hInt7 : (0 : Int) * 6753306188322459053755329023280025000000 < (23064950512424994699617621298095024300201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23064950512424994699617621298095024300200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G036082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G036082P02LogPositive.lo = N3.frac (675255160033) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G036082P02LogPositive.hi = N3.frac (337627580017) (274877906944) := rfl
  have hBridge11 : q11EdgeS003G036082P02LogValue.lo = N3.frac (675255160033) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G036082P02LogValue.hi = N3.frac (337627580017) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (675255160033 : Int) * 549755813888 = (675255160033 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G036082P02LogPositive.lo = q11EdgeS003G036082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (337627580017 : Int) * 274877906944 = (337627580017 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS003G036082P02LogPositive.hi = q11EdgeS003G036082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G036082P02AtanMagnitude : Rat := ((146301913010050011149 : Rat) / 40751696431250000000)
def q11EdgeS003G036082P02AtanReduced : Rat := ((40751696431250000000 : Rat) / 146301913010050011149)
def q11EdgeS003G036082P02AtanRatio : Rat := ((982639571467646403 : Rat) / 36821138145379414388)
def q11EdgeS003G036082P02AtanDown : Rat := ((14671241699 : Rat) / 549755813888)
def q11EdgeS003G036082P02AtanUp : Rat := ((29342483399 : Rat) / 1099511627776)
def q11EdgeS003G036082P02AtanIndex : Nat := 1
theorem q11EdgeS003G036082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G036082P02AtanArgument = q11EdgeS003G036082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G036082P02AtanArgument = N3.frac (146301913010050011149) (40751696431250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (40751696431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40751696431249999999 rfl
  have hInt5 : (0 : Int) * 40751696431250000000 ≤ (146301913010050011149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 146301913010050011149 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G036082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G036082P02AtanMagnitude = N3.frac (146301913010050011149) (40751696431250000000) := rfl
  have hInt8 : (40751696431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (40751696431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (146301913010050011149 : Int) * 40751696431250000000 = (146301913010050011149 : Int) * 40751696431250000000 := rfl
  have hBridge11 : q11EdgeS003G036082P02AtanArgument = q11EdgeS003G036082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G036082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G036082P02AtanMagnitude = q11EdgeS003G036082P02AtanReduced := by
  have hBridge1 : q11EdgeS003G036082P02AtanMagnitude = N3.frac (146301913010050011149) (40751696431250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (40751696431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40751696431249999999 rfl
  have hInt5 : (1 : Int) * 40751696431250000000 < (146301913010050011149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 105550216578800011148 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G036082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (40751696431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (146301913010050011149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (146301913010050011149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 40751696431250000000 * (146301913010050011149 : Int) = (40751696431250000000 : Int) * 1 * (146301913010050011149 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G036082P02AtanMagnitude) = N3.frac (40751696431250000000) (146301913010050011149) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G036082P02AtanReduced = N3.frac (40751696431250000000) (146301913010050011149) := rfl
  have hInt14 : (146301913010050011149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (146301913010050011149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (40751696431250000000 : Int) * 146301913010050011149 = (40751696431250000000 : Int) * 146301913010050011149 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G036082P02AtanMagnitude) = q11EdgeS003G036082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G036082P02AtanIndex_exact : atIdx q11EdgeS003G036082P02AtanReduced = q11EdgeS003G036082P02AtanIndex := by
  have hBridge1 : q11EdgeS003G036082P02AtanReduced = N3.frac (40751696431250000000) (146301913010050011149) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (146301913010050011149 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 146301913010050011148 rfl
  have hInt12 : (1 : Int) * 146301913010050011149 ≤ (40751696431250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 179711658439949988851 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G036082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (146301913010050011149 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 146301913010050011148 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (40751696431250000000 : Int) * 8 < (3 : Int) * 146301913010050011149 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 112892167580150033446 rfl
  have hBridge25 : q11EdgeS003G036082P02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G036082P02AtanIndex]
theorem q11EdgeS003G036082P02AtanRatio_exact : (q11EdgeS003G036082P02AtanReduced - (q11EdgeS003G036082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G036082P02AtanReduced * ((q11EdgeS003G036082P02AtanIndex : Rat) / 4)) = q11EdgeS003G036082P02AtanRatio := by
  have hBridge1 : q11EdgeS003G036082P02AtanReduced = N3.frac (40751696431250000000) (146301913010050011149) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G036082P02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G036082P02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G036082P02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G036082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (146301913010050011149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (585207652040200044596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((40751696431250000000 : Int) * 4 - (1 : Int) * 146301913010050011149) * (585207652040200044596 : Int) = (16704872714949988851 : Int) * 146301913010050011149 * 4 := rfl
  have hBridge16 : (q11EdgeS003G036082P02AtanReduced - ((q11EdgeS003G036082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (16704872714949988851) (585207652040200044596) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (146301913010050011149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (146301913010050011149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40751696431250000000 : Int) * (1 : Int) * (146301913010050011149 : Int) = (10187924107812500000 : Int) * 146301913010050011149 * 4 := rfl
  have hBridge22 : (q11EdgeS003G036082P02AtanReduced * ((q11EdgeS003G036082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (10187924107812500000) (146301913010050011149) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (146301913010050011149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (146301913010050011149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 146301913010050011149 + (10187924107812500000 : Int) * 1) * (146301913010050011149 : Int) = (156489837117862511149 : Int) * 1 * 146301913010050011149 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G036082P02AtanReduced * ((q11EdgeS003G036082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (156489837117862511149) (146301913010050011149) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (585207652040200044596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (146301913010050011149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36821138145379414388 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (156489837117862511149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (16704872714949988851 : Int) * 146301913010050011149 * (36821138145379414388 : Int) = (982639571467646403 : Int) * 585207652040200044596 * (156489837117862511149 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G036082P02AtanReduced - ((q11EdgeS003G036082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G036082P02AtanReduced * ((q11EdgeS003G036082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (982639571467646403) (36821138145379414388) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G036082P02AtanRatio = N3.frac (982639571467646403) (36821138145379414388) := rfl
  have hInt35 : (36821138145379414388 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (36821138145379414388 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (982639571467646403 : Int) * 36821138145379414388 = (982639571467646403 : Int) * 36821138145379414388 := rfl
  have hBridge38 : ((q11EdgeS003G036082P02AtanReduced - ((q11EdgeS003G036082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G036082P02AtanReduced * ((q11EdgeS003G036082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G036082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G036082P02AtanDown_exact : rdn q11EdgeS003G036082P02AtanRatio = q11EdgeS003G036082P02AtanDown := by
  have hBridge1 : q11EdgeS003G036082P02AtanRatio = N3.frac (982639571467646403) (36821138145379414388) := rfl
  have hInt2 : 0 < (36821138145379414388 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (29342483398 : Int) * 36821138145379414388 ≤ (982639571467646403 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15243004791268959304 rfl
  have hInt4 : (982639571467646403 : Int) * 1099511627776 < ((29342483398 : Int)+1) * 36821138145379414388 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21578133354110455083 rfl
  have hBridge5 : (rdn q11EdgeS003G036082P02AtanRatio) = N3.frac (29342483398) 1099511627776 := root129_rdn_cert (29342483398 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G036082P02AtanDown = N3.frac (14671241699) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29342483398 : Int) * 549755813888 = (14671241699 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G036082P02AtanRatio) = q11EdgeS003G036082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G036082P02AtanUp_exact : rup q11EdgeS003G036082P02AtanRatio = q11EdgeS003G036082P02AtanUp := by
  have hBridge1 : q11EdgeS003G036082P02AtanRatio = N3.frac (982639571467646403) (36821138145379414388) := rfl
  have hInt2 : 0 < (36821138145379414388 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((29342483399 : Int)-1) * 36821138145379414388 < (982639571467646403 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15243004791268959303 rfl
  have hInt4 : (982639571467646403 : Int) * 1099511627776 ≤ (29342483399 : Int) * 36821138145379414388 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21578133354110455084 rfl
  have hBridge5 : (rup q11EdgeS003G036082P02AtanRatio) = N3.frac (29342483399) 1099511627776 := root129_rup_cert (29342483399 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G036082P02AtanUp = N3.frac (29342483399) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29342483399 : Int) * 1099511627776 = (29342483399 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G036082P02AtanRatio) = q11EdgeS003G036082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G036082P02AtanH0 : Rat := ((8735715466630605858354579709488445607363932123016932446555790282189446709401340553881038581434155994558118429201285169997 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS003G036082P02AtanH1 : Rat := ((9632856856996714406797516560749101491545003333220077651945888485419054028761675017995592468750363 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS003G036082P02AtanH2 : Rat := ((19121913898877604659290683632613838873957000049069142615476829805683728317 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G036082P02AtanH3 : Rat := ((9038035148728202471987076328026529848271818166639 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G036082P02AtanH4 : Rat := ((3322608795943315942782575 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G036082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G036082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G036082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G036082P02AtanP1 : Rat := ((215245332990476406601 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G036082P02AtanP2 : Rat := ((46330553374181070935041985097229476373201 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G036082P02AtanP3 : Rat := ((9972435388658644863423365427046479412305450506556956495899801 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G036082P02AtanP4 : Rat := ((2146520175957841017116918341639722648055946324601649196610498763776851484630986401 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G036082P02AtanP5 : Rat := ((462028450044821498311817375167143737878781879821791663073934700111883336300138166893681520960577633001 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G036082P02AtanP6 : Rat := ((99449467580971297232689005477582070920747802732860973802141251767033309420131650975993961646089386819823597048124631839601 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G036082P02AtanH6_exact : hsum (-q11EdgeS003G036082P02AtanDown ^ 2) 6 0 = q11EdgeS003G036082P02AtanH6 := by
  have hBridge1 : q11EdgeS003G036082P02AtanDown = N3.frac (14671241699) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14671241699 : Int) * (14671241699 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (215245332990476406601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G036082P02AtanDown * q11EdgeS003G036082P02AtanDown) = N3.frac (215245332990476406601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P02AtanDown ^ 2) = (q11EdgeS003G036082P02AtanDown * q11EdgeS003G036082P02AtanDown) := pow_two q11EdgeS003G036082P02AtanDown
  have hBridge8 : (q11EdgeS003G036082P02AtanDown ^ 2) = N3.frac (215245332990476406601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082P02AtanDown ^ 2)) = N3.frac (-215245332990476406601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (215245332990476406601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G036082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G036082P02AtanH5_exact : hsum (-q11EdgeS003G036082P02AtanDown ^ 2) 5 1 = q11EdgeS003G036082P02AtanH5 := by
  have hBridge1 : q11EdgeS003G036082P02AtanDown = N3.frac (14671241699) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14671241699 : Int) * (14671241699 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (215245332990476406601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G036082P02AtanDown * q11EdgeS003G036082P02AtanDown) = N3.frac (215245332990476406601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P02AtanDown ^ 2) = (q11EdgeS003G036082P02AtanDown * q11EdgeS003G036082P02AtanDown) := pow_two q11EdgeS003G036082P02AtanDown
  have hBridge8 : (q11EdgeS003G036082P02AtanDown ^ 2) = N3.frac (215245332990476406601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082P02AtanDown ^ 2)) = N3.frac (-215245332990476406601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (215245332990476406601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-215245332990476406601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G036082P02AtanDown ^ 2)) * q11EdgeS003G036082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G036082P02AtanDown ^ 2)) * q11EdgeS003G036082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G036082P02AtanDown ^ 2)) * q11EdgeS003G036082P02AtanH6)) = q11EdgeS003G036082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082P02AtanDown ^ 2) 5 0 q11EdgeS003G036082P02AtanH6 q11EdgeS003G036082P02AtanH5 q11EdgeS003G036082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_18952471a95e96e1 : q11EdgeS003G036082P02AtanH4 = N3.frac (3322608795943315942782575) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G036082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P02AtanH4_exact : hsum (-q11EdgeS003G036082P02AtanDown ^ 2) 4 2 = q11EdgeS003G036082P02AtanH4 := by
  have hBridge1 : q11EdgeS003G036082P02AtanDown = N3.frac (14671241699) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14671241699 : Int) * (14671241699 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (215245332990476406601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G036082P02AtanDown * q11EdgeS003G036082P02AtanDown) = N3.frac (215245332990476406601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P02AtanDown ^ 2) = (q11EdgeS003G036082P02AtanDown * q11EdgeS003G036082P02AtanDown) := pow_two q11EdgeS003G036082P02AtanDown
  have hBridge8 : (q11EdgeS003G036082P02AtanDown ^ 2) = N3.frac (215245332990476406601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082P02AtanDown ^ 2)) = N3.frac (-215245332990476406601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (215245332990476406601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082P02AtanH4 = N3.frac (3322608795943315942782575) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_18952471a95e96e1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-215245332990476406601 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-215245332990476406601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G036082P02AtanDown ^ 2)) * q11EdgeS003G036082P02AtanH5) = N3.frac (-215245332990476406601) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-215245332990476406601 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3322608795943315942782575 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G036082P02AtanDown ^ 2)) * q11EdgeS003G036082P02AtanH5)) = N3.frac (3322608795943315942782575) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3322608795943315942782575 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3322608795943315942782575 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G036082P02AtanDown ^ 2)) * q11EdgeS003G036082P02AtanH5)) = q11EdgeS003G036082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082P02AtanDown ^ 2) 4 1 q11EdgeS003G036082P02AtanH5 q11EdgeS003G036082P02AtanH4 q11EdgeS003G036082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2b9a9838a3d8c8e2 : q11EdgeS003G036082P02AtanH3 = N3.frac (9038035148728202471987076328026529848271818166639) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G036082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P02AtanH3_exact : hsum (-q11EdgeS003G036082P02AtanDown ^ 2) 3 3 = q11EdgeS003G036082P02AtanH3 := by
  have hBridge1 : q11EdgeS003G036082P02AtanDown = N3.frac (14671241699) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14671241699 : Int) * (14671241699 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (215245332990476406601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G036082P02AtanDown * q11EdgeS003G036082P02AtanDown) = N3.frac (215245332990476406601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P02AtanDown ^ 2) = (q11EdgeS003G036082P02AtanDown * q11EdgeS003G036082P02AtanDown) := pow_two q11EdgeS003G036082P02AtanDown
  have hBridge8 : (q11EdgeS003G036082P02AtanDown ^ 2) = N3.frac (215245332990476406601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082P02AtanDown ^ 2)) = N3.frac (-215245332990476406601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (215245332990476406601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082P02AtanH3 = N3.frac (9038035148728202471987076328026529848271818166639) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2b9a9838a3d8c8e2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082P02AtanH4 = N3.frac (3322608795943315942782575) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_18952471a95e96e1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-215245332990476406601 : Int) * (3322608795943315942782575 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-715176036679904914031939200781619407037777575 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G036082P02AtanDown ^ 2)) * q11EdgeS003G036082P02AtanH4) = N3.frac (-715176036679904914031939200781619407037777575) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-715176036679904914031939200781619407037777575 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9038035148728202471987076328026529848271818166639 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G036082P02AtanDown ^ 2)) * q11EdgeS003G036082P02AtanH4)) = N3.frac (9038035148728202471987076328026529848271818166639) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9038035148728202471987076328026529848271818166639 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9038035148728202471987076328026529848271818166639 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G036082P02AtanDown ^ 2)) * q11EdgeS003G036082P02AtanH4)) = q11EdgeS003G036082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082P02AtanDown ^ 2) 3 2 q11EdgeS003G036082P02AtanH4 q11EdgeS003G036082P02AtanH3 q11EdgeS003G036082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1389f750a7e7505a : q11EdgeS003G036082P02AtanH2 = N3.frac (19121913898877604659290683632613838873957000049069142615476829805683728317) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G036082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P02AtanH2_exact : hsum (-q11EdgeS003G036082P02AtanDown ^ 2) 2 4 = q11EdgeS003G036082P02AtanH2 := by
  have hBridge1 : q11EdgeS003G036082P02AtanDown = N3.frac (14671241699) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14671241699 : Int) * (14671241699 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (215245332990476406601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G036082P02AtanDown * q11EdgeS003G036082P02AtanDown) = N3.frac (215245332990476406601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P02AtanDown ^ 2) = (q11EdgeS003G036082P02AtanDown * q11EdgeS003G036082P02AtanDown) := pow_two q11EdgeS003G036082P02AtanDown
  have hBridge8 : (q11EdgeS003G036082P02AtanDown ^ 2) = N3.frac (215245332990476406601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082P02AtanDown ^ 2)) = N3.frac (-215245332990476406601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (215245332990476406601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082P02AtanH2 = N3.frac (19121913898877604659290683632613838873957000049069142615476829805683728317) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1389f750a7e7505a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082P02AtanH3 = N3.frac (9038035148728202471987076328026529848271818166639) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2b9a9838a3d8c8e2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-215245332990476406601 : Int) * (9038035148728202471987076328026529848271818166639 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-1945394885167631895691923523615136047494804357433783086737468537584039 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G036082P02AtanDown ^ 2)) * q11EdgeS003G036082P02AtanH3) = N3.frac (-1945394885167631895691923523615136047494804357433783086737468537584039) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-1945394885167631895691923523615136047494804357433783086737468537584039 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19121913898877604659290683632613838873957000049069142615476829805683728317 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G036082P02AtanDown ^ 2)) * q11EdgeS003G036082P02AtanH3)) = N3.frac (19121913898877604659290683632613838873957000049069142615476829805683728317) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19121913898877604659290683632613838873957000049069142615476829805683728317 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19121913898877604659290683632613838873957000049069142615476829805683728317 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G036082P02AtanDown ^ 2)) * q11EdgeS003G036082P02AtanH3)) = q11EdgeS003G036082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082P02AtanDown ^ 2) 2 3 q11EdgeS003G036082P02AtanH3 q11EdgeS003G036082P02AtanH2 q11EdgeS003G036082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d8f055c96a783eda : q11EdgeS003G036082P02AtanH1 = N3.frac (9632856856996714406797516560749101491545003333220077651945888485419054028761675017995592468750363) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G036082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P02AtanH1_exact : hsum (-q11EdgeS003G036082P02AtanDown ^ 2) 1 5 = q11EdgeS003G036082P02AtanH1 := by
  have hBridge1 : q11EdgeS003G036082P02AtanDown = N3.frac (14671241699) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14671241699 : Int) * (14671241699 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (215245332990476406601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G036082P02AtanDown * q11EdgeS003G036082P02AtanDown) = N3.frac (215245332990476406601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P02AtanDown ^ 2) = (q11EdgeS003G036082P02AtanDown * q11EdgeS003G036082P02AtanDown) := pow_two q11EdgeS003G036082P02AtanDown
  have hBridge8 : (q11EdgeS003G036082P02AtanDown ^ 2) = N3.frac (215245332990476406601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082P02AtanDown ^ 2)) = N3.frac (-215245332990476406601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (215245332990476406601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082P02AtanH1 = N3.frac (9632856856996714406797516560749101491545003333220077651945888485419054028761675017995592468750363) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d8f055c96a783eda
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082P02AtanH2 = N3.frac (19121913898877604659290683632613838873957000049069142615476829805683728317) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1389f750a7e7505a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-215245332990476406601 : Int) * (19121913898877604659290683632613838873957000049069142615476829805683728317 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-4115902724579129008147777633057463010167461006226837463615643622601374662699338553318509420517 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G036082P02AtanDown ^ 2)) * q11EdgeS003G036082P02AtanH2) = N3.frac (-4115902724579129008147777633057463010167461006226837463615643622601374662699338553318509420517) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-4115902724579129008147777633057463010167461006226837463615643622601374662699338553318509420517 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9632856856996714406797516560749101491545003333220077651945888485419054028761675017995592468750363 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G036082P02AtanDown ^ 2)) * q11EdgeS003G036082P02AtanH2)) = N3.frac (9632856856996714406797516560749101491545003333220077651945888485419054028761675017995592468750363) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9632856856996714406797516560749101491545003333220077651945888485419054028761675017995592468750363 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9632856856996714406797516560749101491545003333220077651945888485419054028761675017995592468750363 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G036082P02AtanDown ^ 2)) * q11EdgeS003G036082P02AtanH2)) = q11EdgeS003G036082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082P02AtanDown ^ 2) 1 4 q11EdgeS003G036082P02AtanH2 q11EdgeS003G036082P02AtanH1 q11EdgeS003G036082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_86c3ce75086156de : q11EdgeS003G036082P02AtanH0 = N3.frac (8735715466630605858354579709488445607363932123016932446555790282189446709401340553881038581434155994558118429201285169997) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G036082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P02AtanH0_exact : hsum (-q11EdgeS003G036082P02AtanDown ^ 2) 0 6 = q11EdgeS003G036082P02AtanH0 := by
  have hBridge1 : q11EdgeS003G036082P02AtanDown = N3.frac (14671241699) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14671241699 : Int) * (14671241699 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (215245332990476406601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G036082P02AtanDown * q11EdgeS003G036082P02AtanDown) = N3.frac (215245332990476406601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P02AtanDown ^ 2) = (q11EdgeS003G036082P02AtanDown * q11EdgeS003G036082P02AtanDown) := pow_two q11EdgeS003G036082P02AtanDown
  have hBridge8 : (q11EdgeS003G036082P02AtanDown ^ 2) = N3.frac (215245332990476406601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082P02AtanDown ^ 2)) = N3.frac (-215245332990476406601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (215245332990476406601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082P02AtanH0 = N3.frac (8735715466630605858354579709488445607363932123016932446555790282189446709401340553881038581434155994558118429201285169997) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_86c3ce75086156de
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082P02AtanH1 = N3.frac (9632856856996714406797516560749101491545003333220077651945888485419054028761675017995592468750363) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d8f055c96a783eda
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-215245332990476406601 : Int) * (9632856856996714406797516560749101491545003333220077651945888485419054028761675017995592468750363 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-2073427481833851760420223119402190050550857601485006528423263136084550645880871306189103249122897947159393929154346163 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G036082P02AtanDown ^ 2)) * q11EdgeS003G036082P02AtanH1) = N3.frac (-2073427481833851760420223119402190050550857601485006528423263136084550645880871306189103249122897947159393929154346163) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-2073427481833851760420223119402190050550857601485006528423263136084550645880871306189103249122897947159393929154346163 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8735715466630605858354579709488445607363932123016932446555790282189446709401340553881038581434155994558118429201285169997 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G036082P02AtanDown ^ 2)) * q11EdgeS003G036082P02AtanH1)) = N3.frac (8735715466630605858354579709488445607363932123016932446555790282189446709401340553881038581434155994558118429201285169997) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8735715466630605858354579709488445607363932123016932446555790282189446709401340553881038581434155994558118429201285169997 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8735715466630605858354579709488445607363932123016932446555790282189446709401340553881038581434155994558118429201285169997 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G036082P02AtanDown ^ 2)) * q11EdgeS003G036082P02AtanH1)) = q11EdgeS003G036082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082P02AtanDown ^ 2) 0 5 q11EdgeS003G036082P02AtanH1 q11EdgeS003G036082P02AtanH0 q11EdgeS003G036082P02AtanH1_exact hBridge33
theorem q11EdgeS003G036082P02AtanP0_exact : (q11EdgeS003G036082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G036082P02AtanP0 := by
  have hBridge1 : q11EdgeS003G036082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G036082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d1c31cadb5973e0d : q11EdgeS003G036082P02AtanP1 = N3.frac (215245332990476406601) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G036082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P02AtanP1_exact : (q11EdgeS003G036082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G036082P02AtanP1 := by
  have hBridge1 : q11EdgeS003G036082P02AtanP1 = N3.frac (215245332990476406601) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d1c31cadb5973e0d
  have hBridge2 : q11EdgeS003G036082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G036082P02AtanDown = N3.frac (14671241699) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14671241699 : Int) * (14671241699 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (215245332990476406601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G036082P02AtanDown * q11EdgeS003G036082P02AtanDown) = N3.frac (215245332990476406601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P02AtanDown ^ 2) = (q11EdgeS003G036082P02AtanDown * q11EdgeS003G036082P02AtanDown) := pow_two q11EdgeS003G036082P02AtanDown
  have hBridge10 : (q11EdgeS003G036082P02AtanDown ^ 2) = N3.frac (215245332990476406601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (215245332990476406601 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (215245332990476406601 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082P02AtanP0 * (q11EdgeS003G036082P02AtanDown ^ 2)) = N3.frac (215245332990476406601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (215245332990476406601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (215245332990476406601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082P02AtanP0 * (q11EdgeS003G036082P02AtanDown ^ 2)) = q11EdgeS003G036082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P02AtanDown ^ 2) 0 q11EdgeS003G036082P02AtanP0 q11EdgeS003G036082P02AtanP1 q11EdgeS003G036082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d3ad1761cd568309 : q11EdgeS003G036082P02AtanP2 = N3.frac (46330553374181070935041985097229476373201) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G036082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P02AtanP2_exact : (q11EdgeS003G036082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G036082P02AtanP2 := by
  have hBridge1 : q11EdgeS003G036082P02AtanP2 = N3.frac (46330553374181070935041985097229476373201) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d3ad1761cd568309
  have hBridge2 : q11EdgeS003G036082P02AtanP1 = N3.frac (215245332990476406601) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d1c31cadb5973e0d
  have hBridge3 : q11EdgeS003G036082P02AtanDown = N3.frac (14671241699) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14671241699 : Int) * (14671241699 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (215245332990476406601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G036082P02AtanDown * q11EdgeS003G036082P02AtanDown) = N3.frac (215245332990476406601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P02AtanDown ^ 2) = (q11EdgeS003G036082P02AtanDown * q11EdgeS003G036082P02AtanDown) := pow_two q11EdgeS003G036082P02AtanDown
  have hBridge10 : (q11EdgeS003G036082P02AtanDown ^ 2) = N3.frac (215245332990476406601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (215245332990476406601 : Int) * (215245332990476406601 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (46330553374181070935041985097229476373201 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082P02AtanP1 * (q11EdgeS003G036082P02AtanDown ^ 2)) = N3.frac (46330553374181070935041985097229476373201) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (46330553374181070935041985097229476373201 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (46330553374181070935041985097229476373201 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082P02AtanP1 * (q11EdgeS003G036082P02AtanDown ^ 2)) = q11EdgeS003G036082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P02AtanDown ^ 2) 1 q11EdgeS003G036082P02AtanP1 q11EdgeS003G036082P02AtanP2 q11EdgeS003G036082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_353b8e9918e858ef : q11EdgeS003G036082P02AtanP3 = N3.frac (9972435388658644863423365427046479412305450506556956495899801) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G036082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P02AtanP3_exact : (q11EdgeS003G036082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G036082P02AtanP3 := by
  have hBridge1 : q11EdgeS003G036082P02AtanP3 = N3.frac (9972435388658644863423365427046479412305450506556956495899801) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_353b8e9918e858ef
  have hBridge2 : q11EdgeS003G036082P02AtanP2 = N3.frac (46330553374181070935041985097229476373201) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d3ad1761cd568309
  have hBridge3 : q11EdgeS003G036082P02AtanDown = N3.frac (14671241699) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14671241699 : Int) * (14671241699 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (215245332990476406601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G036082P02AtanDown * q11EdgeS003G036082P02AtanDown) = N3.frac (215245332990476406601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P02AtanDown ^ 2) = (q11EdgeS003G036082P02AtanDown * q11EdgeS003G036082P02AtanDown) := pow_two q11EdgeS003G036082P02AtanDown
  have hBridge10 : (q11EdgeS003G036082P02AtanDown ^ 2) = N3.frac (215245332990476406601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (46330553374181070935041985097229476373201 : Int) * (215245332990476406601 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (9972435388658644863423365427046479412305450506556956495899801 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082P02AtanP2 * (q11EdgeS003G036082P02AtanDown ^ 2)) = N3.frac (9972435388658644863423365427046479412305450506556956495899801) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9972435388658644863423365427046479412305450506556956495899801 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (9972435388658644863423365427046479412305450506556956495899801 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082P02AtanP2 * (q11EdgeS003G036082P02AtanDown ^ 2)) = q11EdgeS003G036082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P02AtanDown ^ 2) 2 q11EdgeS003G036082P02AtanP2 q11EdgeS003G036082P02AtanP3 q11EdgeS003G036082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8555c481dccd1308 : q11EdgeS003G036082P02AtanP4 = N3.frac (2146520175957841017116918341639722648055946324601649196610498763776851484630986401) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G036082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P02AtanP4_exact : (q11EdgeS003G036082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G036082P02AtanP4 := by
  have hBridge1 : q11EdgeS003G036082P02AtanP4 = N3.frac (2146520175957841017116918341639722648055946324601649196610498763776851484630986401) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8555c481dccd1308
  have hBridge2 : q11EdgeS003G036082P02AtanP3 = N3.frac (9972435388658644863423365427046479412305450506556956495899801) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_353b8e9918e858ef
  have hBridge3 : q11EdgeS003G036082P02AtanDown = N3.frac (14671241699) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14671241699 : Int) * (14671241699 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (215245332990476406601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G036082P02AtanDown * q11EdgeS003G036082P02AtanDown) = N3.frac (215245332990476406601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P02AtanDown ^ 2) = (q11EdgeS003G036082P02AtanDown * q11EdgeS003G036082P02AtanDown) := pow_two q11EdgeS003G036082P02AtanDown
  have hBridge10 : (q11EdgeS003G036082P02AtanDown ^ 2) = N3.frac (215245332990476406601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9972435388658644863423365427046479412305450506556956495899801 : Int) * (215245332990476406601 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (2146520175957841017116918341639722648055946324601649196610498763776851484630986401 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082P02AtanP3 * (q11EdgeS003G036082P02AtanDown ^ 2)) = N3.frac (2146520175957841017116918341639722648055946324601649196610498763776851484630986401) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2146520175957841017116918341639722648055946324601649196610498763776851484630986401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (2146520175957841017116918341639722648055946324601649196610498763776851484630986401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082P02AtanP3 * (q11EdgeS003G036082P02AtanDown ^ 2)) = q11EdgeS003G036082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P02AtanDown ^ 2) 3 q11EdgeS003G036082P02AtanP3 q11EdgeS003G036082P02AtanP4 q11EdgeS003G036082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9fed62c140e4eff0 : q11EdgeS003G036082P02AtanP5 = N3.frac (462028450044821498311817375167143737878781879821791663073934700111883336300138166893681520960577633001) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G036082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P02AtanP5_exact : (q11EdgeS003G036082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G036082P02AtanP5 := by
  have hBridge1 : q11EdgeS003G036082P02AtanP5 = N3.frac (462028450044821498311817375167143737878781879821791663073934700111883336300138166893681520960577633001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9fed62c140e4eff0
  have hBridge2 : q11EdgeS003G036082P02AtanP4 = N3.frac (2146520175957841017116918341639722648055946324601649196610498763776851484630986401) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8555c481dccd1308
  have hBridge3 : q11EdgeS003G036082P02AtanDown = N3.frac (14671241699) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14671241699 : Int) * (14671241699 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (215245332990476406601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G036082P02AtanDown * q11EdgeS003G036082P02AtanDown) = N3.frac (215245332990476406601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P02AtanDown ^ 2) = (q11EdgeS003G036082P02AtanDown * q11EdgeS003G036082P02AtanDown) := pow_two q11EdgeS003G036082P02AtanDown
  have hBridge10 : (q11EdgeS003G036082P02AtanDown ^ 2) = N3.frac (215245332990476406601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2146520175957841017116918341639722648055946324601649196610498763776851484630986401 : Int) * (215245332990476406601 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (462028450044821498311817375167143737878781879821791663073934700111883336300138166893681520960577633001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082P02AtanP4 * (q11EdgeS003G036082P02AtanDown ^ 2)) = N3.frac (462028450044821498311817375167143737878781879821791663073934700111883336300138166893681520960577633001) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (462028450044821498311817375167143737878781879821791663073934700111883336300138166893681520960577633001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (462028450044821498311817375167143737878781879821791663073934700111883336300138166893681520960577633001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082P02AtanP4 * (q11EdgeS003G036082P02AtanDown ^ 2)) = q11EdgeS003G036082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P02AtanDown ^ 2) 4 q11EdgeS003G036082P02AtanP4 q11EdgeS003G036082P02AtanP5 q11EdgeS003G036082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_855baf9a6019b301 : q11EdgeS003G036082P02AtanP6 = N3.frac (99449467580971297232689005477582070920747802732860973802141251767033309420131650975993961646089386819823597048124631839601) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G036082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P02AtanP6_exact : (q11EdgeS003G036082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G036082P02AtanP6 := by
  have hBridge1 : q11EdgeS003G036082P02AtanP6 = N3.frac (99449467580971297232689005477582070920747802732860973802141251767033309420131650975993961646089386819823597048124631839601) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_855baf9a6019b301
  have hBridge2 : q11EdgeS003G036082P02AtanP5 = N3.frac (462028450044821498311817375167143737878781879821791663073934700111883336300138166893681520960577633001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9fed62c140e4eff0
  have hBridge3 : q11EdgeS003G036082P02AtanDown = N3.frac (14671241699) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14671241699 : Int) * (14671241699 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (215245332990476406601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G036082P02AtanDown * q11EdgeS003G036082P02AtanDown) = N3.frac (215245332990476406601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P02AtanDown ^ 2) = (q11EdgeS003G036082P02AtanDown * q11EdgeS003G036082P02AtanDown) := pow_two q11EdgeS003G036082P02AtanDown
  have hBridge10 : (q11EdgeS003G036082P02AtanDown ^ 2) = N3.frac (215245332990476406601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (462028450044821498311817375167143737878781879821791663073934700111883336300138166893681520960577633001 : Int) * (215245332990476406601 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (99449467580971297232689005477582070920747802732860973802141251767033309420131650975993961646089386819823597048124631839601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082P02AtanP5 * (q11EdgeS003G036082P02AtanDown ^ 2)) = N3.frac (99449467580971297232689005477582070920747802732860973802141251767033309420131650975993961646089386819823597048124631839601) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (99449467580971297232689005477582070920747802732860973802141251767033309420131650975993961646089386819823597048124631839601 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (99449467580971297232689005477582070920747802732860973802141251767033309420131650975993961646089386819823597048124631839601 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082P02AtanP5 * (q11EdgeS003G036082P02AtanDown ^ 2)) = q11EdgeS003G036082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P02AtanDown ^ 2) 5 q11EdgeS003G036082P02AtanP5 q11EdgeS003G036082P02AtanP6 q11EdgeS003G036082P02AtanP5_exact hBridge19
def q11EdgeS003G036082P02AtanSeries : QI := ⟨((503556685213467415296621939912405014504216486925435211872837324486200228363149015142111317051405401170774114738495117289342493192945386499273812748984364981 : Rat) / (45045 * 2 ^ 507)), ((503556685230632840532439175666124896356727098944134604952265479337081158369380480163797094295410584040963964225934288593732917762847262278800141509944692811 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS003G036082P02AtanShifted : QI := ⟨((488966199552675951340113676766142397959444502055862153770932680052350494293760834733983705385646521394009582196665355211281649932720961032227873419588174500782412263845797 : Rat) / (4295825958251953125 * 2 ^ 507)), ((488966199554312973861472586851485415513670910944818298986462828266468255189247077896016186201526497246338586124134339968767899607103410877500942585691951066115046138974299 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS003G036082P02AtanPositive : QI := ⟨((2338349837855415655285618310104739982060722743099606329661948100282435206014940135557182782023557407964437393611931711594980783920695917175124029579666318482650202851766181 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2338349837857052677815976846650817967298954531010388598156994767110078958941815225134980054517846109727698825597800376086284275458269647745409927805896401659926634549481563 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS003G036082P02AtanValue : QI := ⟨((714208208459 : Rat) / 549755813888), ((178552052115 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_de664b93f6574812 : q11EdgeS003G036082P02AtanSeries.lo = N3.frac (503556685213467415296621939912405014504216486925435211872837324486200228363149015142111317051405401170774114738495117289342493192945386499273812748984364981) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G036082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_990b693cedab24b2 : q11EdgeS003G036082P02AtanSeries.hi = N3.frac (503556685230632840532439175666124896356727098944134604952265479337081158369380480163797094295410584040963964225934288593732917762847262278800141509944692811) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G036082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P02AtanSeries_exact : atser q11EdgeS003G036082P02AtanRatio = q11EdgeS003G036082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G036082P02AtanRatio q11EdgeS003G036082P02AtanDown q11EdgeS003G036082P02AtanUp q11EdgeS003G036082P02AtanH0 q11EdgeS003G036082P02AtanP6 q11EdgeS003G036082P02AtanSeries
    q11EdgeS003G036082P02AtanDown_exact q11EdgeS003G036082P02AtanUp_exact q11EdgeS003G036082P02AtanH0_exact q11EdgeS003G036082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082P02AtanDown = N3.frac (14671241699) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G036082P02AtanUp = N3.frac (29342483399) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G036082P02AtanH0 = N3.frac (8735715466630605858354579709488445607363932123016932446555790282189446709401340553881038581434155994558118429201285169997) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_86c3ce75086156de
  have hBridge7 : q11EdgeS003G036082P02AtanP6 = N3.frac (99449467580971297232689005477582070920747802732860973802141251767033309420131650975993961646089386819823597048124631839601) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_855baf9a6019b301
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (14671241699 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14671241699 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G036082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (14671241699 : Int) * (8735715466630605858354579709488445607363932123016932446555790282189446709401340553881038581434155994558118429201285169997 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (128163793024630187698725397361466189153451102431811616992975399317956787580707282860599249521364596650231884177478274250450290104903 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G036082P02AtanDown * q11EdgeS003G036082P02AtanH0) = N3.frac (128163793024630187698725397361466189153451102431811616992975399317956787580707282860599249521364596650231884177478274250450290104903) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (14671241699 : Int) * (99449467580971297232689005477582070920747802732860973802141251767033309420131650975993961646089386819823597048124631839601 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1459047175717294754882350243061541488587250487716976076415721308412556522686604987868716658074313292192336956836619408394177270722099 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G036082P02AtanDown * q11EdgeS003G036082P02AtanP6) = N3.frac (1459047175717294754882350243061541488587250487716976076415721308412556522686604987868716658074313292192336956836619408394177270722099) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1459047175717294754882350243061541488587250487716976076415721308412556522686604987868716658074313292192336956836619408394177270722099 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1459047175717294754882350243061541488587250487716976076415721308412556522686604987868716658074313292192336956836619408394177270722099 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G036082P02AtanDown * q11EdgeS003G036082P02AtanP6) / (13 : Rat)) = N3.frac (1459047175717294754882350243061541488587250487716976076415721308412556522686604987868716658074313292192336956836619408394177270722099) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((128163793024630187698725397361466189153451102431811616992975399317956787580707282860599249521364596650231884177478274250450290104903 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1459047175717294754882350243061541488587250487716976076415721308412556522686604987868716658074313292192336956836619408394177270722099 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (503556685213467415296621939912405014504216486925435211872837324486200228363149015142111317051405401170774114738495117289342493192945386499273812748984364981 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G036082P02AtanDown * q11EdgeS003G036082P02AtanH0) - ((q11EdgeS003G036082P02AtanDown * q11EdgeS003G036082P02AtanP6) / (13 : Rat))) = N3.frac (503556685213467415296621939912405014504216486925435211872837324486200228363149015142111317051405401170774114738495117289342493192945386499273812748984364981) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((128163793024630187698725397361466189153451102431811616992975399317956787580707282860599249521364596650231884177478274250450290104903 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1459047175717294754882350243061541488587250487716976076415721308412556522686604987868716658074313292192336956836619408394177270722099 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (503556685213467415306733136840125867155551174109851694388746970366078872572709963809410333753623573736704321178950108404235388303823158999445461235088511051 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G036082P02AtanDown * q11EdgeS003G036082P02AtanH0) + ((q11EdgeS003G036082P02AtanDown * q11EdgeS003G036082P02AtanP6) / (13 : Rat))) = N3.frac (503556685213467415306733136840125867155551174109851694388746970366078872572709963809410333753623573736704321178950108404235388303823158999445461235088511051) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((29342483399 : Int) * 549755813888 - (14671241699 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G036082P02AtanUp - q11EdgeS003G036082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((503556685213467415306733136840125867155551174109851694388746970366078872572709963809410333753623573736704321178950108404235388303823158999445461235088511051 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (503556685230632840532439175666124896356727098944134604952265479337081158369380480163797094295410584040963964225934288593732917762847262278800141509944692811 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G036082P02AtanDown * q11EdgeS003G036082P02AtanH0) + ((q11EdgeS003G036082P02AtanDown * q11EdgeS003G036082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G036082P02AtanUp - q11EdgeS003G036082P02AtanDown)) = N3.frac (503556685230632840532439175666124896356727098944134604952265479337081158369380480163797094295410584040963964225934288593732917762847262278800141509944692811) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G036082P02AtanSeries.lo = N3.frac (503556685213467415296621939912405014504216486925435211872837324486200228363149015142111317051405401170774114738495117289342493192945386499273812748984364981) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_de664b93f6574812
  have hBridge52 : q11EdgeS003G036082P02AtanSeries.hi = N3.frac (503556685230632840532439175666124896356727098944134604952265479337081158369380480163797094295410584040963964225934288593732917762847262278800141509944692811) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_990b693cedab24b2
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (503556685213467415296621939912405014504216486925435211872837324486200228363149015142111317051405401170774114738495117289342493192945386499273812748984364981 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (503556685213467415296621939912405014504216486925435211872837324486200228363149015142111317051405401170774114738495117289342493192945386499273812748984364981 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G036082P02AtanDown * q11EdgeS003G036082P02AtanH0) - ((q11EdgeS003G036082P02AtanDown * q11EdgeS003G036082P02AtanP6) / (13 : Rat))) = q11EdgeS003G036082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (503556685230632840532439175666124896356727098944134604952265479337081158369380480163797094295410584040963964225934288593732917762847262278800141509944692811 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (503556685230632840532439175666124896356727098944134604952265479337081158369380480163797094295410584040963964225934288593732917762847262278800141509944692811 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G036082P02AtanDown * q11EdgeS003G036082P02AtanH0) + ((q11EdgeS003G036082P02AtanDown * q11EdgeS003G036082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G036082P02AtanUp - q11EdgeS003G036082P02AtanDown)) = q11EdgeS003G036082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8331b77d1fe85666 : q11EdgeS003G036082P02AtanShifted.lo = N3.frac (488966199552675951340113676766142397959444502055862153770932680052350494293760834733983705385646521394009582196665355211281649932720961032227873419588174500782412263845797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G036082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_50d34a37b129ecfc : q11EdgeS003G036082P02AtanShifted.hi = N3.frac (488966199554312973861472586851485415513670910944818298986462828266468255189247077896016186201526497246338586124134339968767899607103410877500942585691951066115046138974299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G036082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P02AtanShifted_exact : atanS q11EdgeS003G036082P02AtanReduced = q11EdgeS003G036082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G036082P02AtanReduced q11EdgeS003G036082P02AtanRatio q11EdgeS003G036082P02AtanIndex q11EdgeS003G036082P02AtanSeries q11EdgeS003G036082P02AtanShifted
    q11EdgeS003G036082P02AtanIndex_exact q11EdgeS003G036082P02AtanRatio_exact q11EdgeS003G036082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G036082P02AtanSeries.lo = N3.frac (503556685213467415296621939912405014504216486925435211872837324486200228363149015142111317051405401170774114738495117289342493192945386499273812748984364981) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_de664b93f6574812
  have hBridge9 : q11EdgeS003G036082P02AtanSeries.hi = N3.frac (503556685230632840532439175666124896356727098944134604952265479337081158369380480163797094295410584040963964225934288593732917762847262278800141509944692811) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_990b693cedab24b2
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (503556685213467415296621939912405014504216486925435211872837324486200228363149015142111317051405401170774114738495117289342493192945386499273812748984364981 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (488966199552675951340113676766142397959444502055862153770932680052350494293760834733983705385646521394009582196665355211281649932720961032227873419588174500782412263845797 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G036082P02AtanSeries.lo) = N3.frac (488966199552675951340113676766142397959444502055862153770932680052350494293760834733983705385646521394009582196665355211281649932720961032227873419588174500782412263845797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (503556685230632840532439175666124896356727098944134604952265479337081158369380480163797094295410584040963964225934288593732917762847262278800141509944692811 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (488966199554312973861472586851485415513670910944818298986462828266468255189247077896016186201526497246338586124134339968767899607103410877500942585691951066115046138974299 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G036082P02AtanSeries.hi) = N3.frac (488966199554312973861472586851485415513670910944818298986462828266468255189247077896016186201526497246338586124134339968767899607103410877500942585691951066115046138974299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G036082P02AtanShifted.lo = N3.frac (488966199552675951340113676766142397959444502055862153770932680052350494293760834733983705385646521394009582196665355211281649932720961032227873419588174500782412263845797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8331b77d1fe85666
  have hBridge21 : q11EdgeS003G036082P02AtanShifted.hi = N3.frac (488966199554312973861472586851485415513670910944818298986462828266468255189247077896016186201526497246338586124134339968767899607103410877500942585691951066115046138974299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_50d34a37b129ecfc
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (488966199552675951340113676766142397959444502055862153770932680052350494293760834733983705385646521394009582196665355211281649932720961032227873419588174500782412263845797 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (488966199552675951340113676766142397959444502055862153770932680052350494293760834733983705385646521394009582196665355211281649932720961032227873419588174500782412263845797 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G036082P02AtanSeries.lo) = q11EdgeS003G036082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (488966199554312973861472586851485415513670910944818298986462828266468255189247077896016186201526497246338586124134339968767899607103410877500942585691951066115046138974299 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (488966199554312973861472586851485415513670910944818298986462828266468255189247077896016186201526497246338586124134339968767899607103410877500942585691951066115046138974299 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G036082P02AtanSeries.hi) = q11EdgeS003G036082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G036082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_d909f6c4f2ba7550 : q11EdgeS003G036082P02AtanPositive.lo = N3.frac (2338349837855415655285618310104739982060722743099606329661948100282435206014940135557182782023557407964437393611931711594980783920695917175124029579666318482650202851766181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G036082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e926bca26a7c4208 : q11EdgeS003G036082P02AtanPositive.hi = N3.frac (2338349837857052677815976846650817967298954531010388598156994767110078958941815225134980054517846109727698825597800376086284275458269647745409927805896401659926634549481563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G036082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P02AtanPositive_exact : atanP q11EdgeS003G036082P02AtanMagnitude = q11EdgeS003G036082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G036082P02AtanMagnitude q11EdgeS003G036082P02AtanReduced q11EdgeS003G036082P02AtanShifted q11EdgeS003G036082P02AtanPositive
    q11EdgeS003G036082P02AtanReduced_exact q11EdgeS003G036082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082P02AtanMagnitude = N3.frac (146301913010050011149) (40751696431250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40751696431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40751696431249999999 rfl
  have hInt7 : (1 : Int) * 40751696431250000000 < (146301913010050011149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 105550216578800011148 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G036082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G036082P02AtanShifted.lo = N3.frac (488966199552675951340113676766142397959444502055862153770932680052350494293760834733983705385646521394009582196665355211281649932720961032227873419588174500782412263845797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8331b77d1fe85666
  have hBridge24 : q11EdgeS003G036082P02AtanShifted.hi = N3.frac (488966199554312973861472586851485415513670910944818298986462828266468255189247077896016186201526497246338586124134339968767899607103410877500942585691951066115046138974299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_50d34a37b129ecfc
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (488966199554312973861472586851485415513670910944818298986462828266468255189247077896016186201526497246338586124134339968767899607103410877500942585691951066115046138974299 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2338349837855415655285618310104739982060722743099606329661948100282435206014940135557182782023557407964437393611931711594980783920695917175124029579666318482650202851766181 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G036082P02AtanShifted.hi) = N3.frac (2338349837855415655285618310104739982060722743099606329661948100282435206014940135557182782023557407964437393611931711594980783920695917175124029579666318482650202851766181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (488966199552675951340113676766142397959444502055862153770932680052350494293760834733983705385646521394009582196665355211281649932720961032227873419588174500782412263845797 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2338349837857052677815976846650817967298954531010388598156994767110078958941815225134980054517846109727698825597800376086284275458269647745409927805896401659926634549481563 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G036082P02AtanShifted.lo) = N3.frac (2338349837857052677815976846650817967298954531010388598156994767110078958941815225134980054517846109727698825597800376086284275458269647745409927805896401659926634549481563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G036082P02AtanPositive.lo = N3.frac (2338349837855415655285618310104739982060722743099606329661948100282435206014940135557182782023557407964437393611931711594980783920695917175124029579666318482650202851766181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d909f6c4f2ba7550
  have hBridge46 : q11EdgeS003G036082P02AtanPositive.hi = N3.frac (2338349837857052677815976846650817967298954531010388598156994767110078958941815225134980054517846109727698825597800376086284275458269647745409927805896401659926634549481563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e926bca26a7c4208
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2338349837855415655285618310104739982060722743099606329661948100282435206014940135557182782023557407964437393611931711594980783920695917175124029579666318482650202851766181 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2338349837855415655285618310104739982060722743099606329661948100282435206014940135557182782023557407964437393611931711594980783920695917175124029579666318482650202851766181 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G036082P02AtanShifted.hi) = q11EdgeS003G036082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2338349837857052677815976846650817967298954531010388598156994767110078958941815225134980054517846109727698825597800376086284275458269647745409927805896401659926634549481563 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2338349837857052677815976846650817967298954531010388598156994767110078958941815225134980054517846109727698825597800376086284275458269647745409927805896401659926634549481563 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G036082P02AtanShifted.lo) = q11EdgeS003G036082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G036082P02AtanValue_exact : atanI q11EdgeS003G036082P02AtanArgument = q11EdgeS003G036082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G036082P02AtanArgument q11EdgeS003G036082P02AtanMagnitude q11EdgeS003G036082P02AtanPositive q11EdgeS003G036082P02AtanValue
    q11EdgeS003G036082P02AtanMagnitude_exact q11EdgeS003G036082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082P02AtanArgument = N3.frac (146301913010050011149) (40751696431250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40751696431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40751696431249999999 rfl
  have hInt7 : (0 : Int) * 40751696431250000000 ≤ (146301913010050011149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 146301913010050011149 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G036082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G036082P02AtanPositive.lo = N3.frac (2338349837855415655285618310104739982060722743099606329661948100282435206014940135557182782023557407964437393611931711594980783920695917175124029579666318482650202851766181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d909f6c4f2ba7550
  have hBridge10 : q11EdgeS003G036082P02AtanPositive.hi = N3.frac (2338349837857052677815976846650817967298954531010388598156994767110078958941815225134980054517846109727698825597800376086284275458269647745409927805896401659926634549481563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e926bca26a7c4208
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1428416416918 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2338349837855415655285618310104739982060722743099606329661948100282435206014940135557182782023557407964437393611931711594980783920695917175124029579666318482650202851766181 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1460860876667014146814060301307721875221877723826190669541091120477612701743239072866161101568941996481947055090585830476000158775507631319011034412790951962030907857043456 rfl
  have hInt13 : (2338349837855415655285618310104739982060722743099606329661948100282435206014940135557182782023557407964437393611931711594980783920695917175124029579666318482650202851766181 : Int) * 1099511627776 < ((1428416416918 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 339064415479979389987015503057502780681425998879007736736678162675345633938506109320324510110993950281501317547670314526565653249753691069748530104585048037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS003G036082P02AtanPositive.lo) = N3.frac (1428416416918) 1099511627776 := root129_rdn_cert (1428416416918 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1428416416920 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2338349837857052677815976846650817967298954531010388598156994767110078958941815225134980054517846109727698825597800376086284275458269647745409927805896401659926634549481563 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1460860891580521504688374874869229493089584295627634700009046652590648404771185559408077628898384527141666206636642661983367911702147045350761324042498342237953751030693887 rfl
  have hInt17 : (2338349837857052677815976846650817967298954531010388598156994767110078958941815225134980054517846109727698825597800376086284275458269647745409927805896401659926634549481563 : Int) * 1099511627776 ≤ (1428416416920 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 339064400566472032112700929495995162813719427077563706268722630562309930910559622778407982781551419621782166001613483019197900323114277037998240474877657762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS003G036082P02AtanPositive.hi) = N3.frac (1428416416920) 1099511627776 := root129_rup_cert (1428416416920 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G036082P02AtanValue.lo = N3.frac (714208208459) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G036082P02AtanValue.hi = N3.frac (178552052115) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1428416416918 : Int) * 549755813888 = (714208208459 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G036082P02AtanPositive.lo) = q11EdgeS003G036082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1428416416920 : Int) * 137438953472 = (178552052115 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G036082P02AtanPositive.hi) = q11EdgeS003G036082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G036082P02 : EV := ⟨⟨((-23480232329 : Rat) / 549755813888), ((-23480232327 : Rat) / 549755813888)⟩, ⟨((675255160033 : Rat) / 1099511627776), ((337627580017 : Rat) / 549755813888)⟩, ⟨((714208208459 : Rat) / 549755813888), ((178552052115 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS003G036082P02AtU_exact : edge q11EdgeS003G036082P02U q11EdgeS003G036082Y = q11EdgeS003G036082P02 := by
  refine q11Edge082_exact q11EdgeS003G036082P02U q11EdgeS003G036082Y q11EdgeS003G036082P02LogArgument q11EdgeS003G036082P02AtanArgument q11EdgeS003G036082P02LogValue q11EdgeS003G036082P02AtanValue q11EdgeS003G036082P02
    q11EdgeS003G036082P02LogArgument_exact q11EdgeS003G036082P02AtanArgument_exact q11EdgeS003G036082P02LogValue_exact q11EdgeS003G036082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082P02U = N3.frac (146301913010050011149) (82178501983928005000) := rfl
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
  have hInt18 : (0 : Int) * 82178501983928005000 ≤ (146301913010050011149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 146301913010050011149 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G036082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (16435700396785601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16435700396785600 rfl
  have hInt22 : (0 : Int) * 16435700396785601 ≤ (8150339286250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8150339286250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G036082P02LogValue.lo = N3.frac (675255160033) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G036082P02LogValue.hi = N3.frac (337627580017) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (675255160033 : Int) * (1099511627776 : Int) = (675255160033 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P02LogValue.lo) = N3.frac (675255160033) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (337627580017 : Int) * (549755813888 : Int) = (337627580017 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P02LogValue.hi) = N3.frac (337627580017) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G036082P02AtanValue.lo = N3.frac (714208208459) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G036082P02AtanValue.hi = N3.frac (178552052115) (137438953472) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((675255160033 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-424256467743 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P02LogValue.lo) - (1 : Rat)) = N3.frac (-424256467743) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (90356218484541926167942266880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (146301913010050011149 : Int) * (-424256467743 : Int) * (90356218484541926167942266880000 : Int) = (-62069532837687474589852508866707 : Int) * 82178501983928005000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G036082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P02LogValue.lo) - (1 : Rat))) = N3.frac (-62069532837687474589852508866707) (90356218484541926167942266880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (16435700396785601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (564726365528387038549639168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (8150339286250000 : Int) * (714208208459 : Int) * (564726365528387038549639168 : Int) = (363814951247851079524296875 : Int) * 16435700396785601 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G036082Y * q11EdgeS003G036082P02AtanValue.lo) = N3.frac (363814951247851079524296875) (564726365528387038549639168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (90356218484541926167942266880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (564726365528387038549639168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (90356218484541926167942266880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-62069532837687474589852508866707 : Int) * 564726365528387038549639168 + (363814951247851079524296875 : Int) * 90356218484541926167942266880000) * (90356218484541926167942266880000 : Int) = (-3859140638031301865965008866707 : Int) * 90356218484541926167942266880000 * 564726365528387038549639168 := rfl
  have hBridge57 : ((q11EdgeS003G036082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082P02AtanValue.lo)) = N3.frac (-3859140638031301865965008866707) (90356218484541926167942266880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((337627580017 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-212128233871 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P02LogValue.hi) - (1 : Rat)) = N3.frac (-212128233871) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (45178109242270963083971133440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (146301913010050011149 : Int) * (-212128233871 : Int) * (45178109242270963083971133440000 : Int) = (-31034766418770586338421229427779 : Int) * 82178501983928005000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS003G036082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P02LogValue.hi) - (1 : Rat))) = N3.frac (-31034766418770586338421229427779) (45178109242270963083971133440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (16435700396785601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (141181591382096759637409792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (8150339286250000 : Int) * (178552052115 : Int) * (141181591382096759637409792 : Int) = (90953737812090118932421875 : Int) * 16435700396785601 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS003G036082Y * q11EdgeS003G036082P02AtanValue.hi) = N3.frac (90953737812090118932421875) (141181591382096759637409792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (45178109242270963083971133440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (141181591382096759637409792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (45178109242270963083971133440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-31034766418770586338421229427779 : Int) * 141181591382096759637409792 + (90953737812090118932421875 : Int) * 45178109242270963083971133440000) * (45178109242270963083971133440000 : Int) = (-1929570318901748280046229427779 : Int) * 45178109242270963083971133440000 * 141181591382096759637409792 := rfl
  have hBridge77 : ((q11EdgeS003G036082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082P02AtanValue.hi)) = N3.frac (-1929570318901748280046229427779) (45178109242270963083971133440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (90356218484541926167942266880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-46960464658 : Int) * 90356218484541926167942266880000 ≤ (-3859140638031301865965008866707 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35549516441285124311357344186368 rfl
  have hInt80 : (-3859140638031301865965008866707 : Int) * 1099511627776 < ((-46960464658 : Int)+1) * 90356218484541926167942266880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54806702043256801856584922693631 rfl
  have hBridge81 : (rdn ((q11EdgeS003G036082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082P02AtanValue.lo))) = N3.frac (-46960464658) 1099511627776 := root129_rdn_cert (-46960464658 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (45178109242270963083971133440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-46960464654 : Int)-1) * 45178109242270963083971133440000 < (-1929570318901748280046229427779 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7477721831798190280967240810495 rfl
  have hInt84 : (-1929570318901748280046229427779 : Int) * 1099511627776 ≤ (-46960464654 : Int) * 45178109242270963083971133440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37700387410472772803003892629504 rfl
  have hBridge85 : (rup ((q11EdgeS003G036082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082P02AtanValue.hi))) = N3.frac (-46960464654) 1099511627776 := root129_rup_cert (-46960464654 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G036082P02.g.lo = N3.frac (-23480232329) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-46960464658 : Int) * 549755813888 = (-23480232329 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G036082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082P02AtanValue.lo))) = q11EdgeS003G036082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G036082P02.g.hi = N3.frac (-23480232327) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-46960464654 : Int) * 549755813888 = (-23480232327 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G036082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082P02AtanValue.hi))) = q11EdgeS003G036082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G036082P02.l.lo = N3.frac (675255160033) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (675255160033 : Int) * 1099511627776 = (675255160033 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P02LogValue.lo) = q11EdgeS003G036082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G036082P02.l.hi = N3.frac (337627580017) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (337627580017 : Int) * 549755813888 = (337627580017 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P02LogValue.hi) = q11EdgeS003G036082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G036082P02.a.lo = N3.frac (714208208459) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (714208208459 : Int) * 549755813888 = (714208208459 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G036082P02AtanValue.lo = q11EdgeS003G036082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G036082P02.a.hi = N3.frac (178552052115) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (178552052115 : Int) * 137438953472 = (178552052115 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS003G036082P02AtanValue.hi = q11EdgeS003G036082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G036082P02_exact : edge (q11EdgeS003G036082X - pinnedEdge 2) q11EdgeS003G036082Y = q11EdgeS003G036082P02 := by
  rw [q11EdgeS003G036082P02U_exact]
  exact q11EdgeS003G036082P02AtU_exact

end Li2Lean.P0.Q11Data
end
