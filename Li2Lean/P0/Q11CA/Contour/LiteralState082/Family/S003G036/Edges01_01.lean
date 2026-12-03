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
def q11EdgeS003G036082P01U : Rat := ((78287112879020505887 : Rat) / 41089250991964002500)
def q11EdgeS003G036082P01LogArgument : Rat := ((6544047233438686858515647082837401656769 : Rat) / 1688326547080614763438832255820006250000)
def q11EdgeS003G036082P01AtanArgument : Rat := ((11183873268431500841 : Rat) / 2910835459375000000)
theorem q11EdgeS003G036082P01U_exact : q11EdgeS003G036082X - pinnedEdge 1 = q11EdgeS003G036082P01U := by
  have hBridge1 : q11EdgeS003G036082X = N3.frac (187391164002014013649) (82178501983928005000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (41089250991964002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187391164002014013649 : Int) * 32 - (12 : Int) * 82178501983928005000) * (41089250991964002500 : Int) = (78287112879020505887 : Int) * 82178501983928005000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G036082X - pinnedEdge 1) = N3.frac (78287112879020505887) (41089250991964002500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G036082P01U = N3.frac (78287112879020505887) (41089250991964002500) := rfl
  have hInt9 : (41089250991964002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (41089250991964002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (78287112879020505887 : Int) * 41089250991964002500 = (78287112879020505887 : Int) * 41089250991964002500 := rfl
  have hBridge12 : (q11EdgeS003G036082X - pinnedEdge 1) = q11EdgeS003G036082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G036082P01LogArgument_exact : q11EdgeS003G036082P01U ^ 2 + q11EdgeS003G036082Y ^ 2 = q11EdgeS003G036082P01LogArgument := by
  have hBridge1 : q11EdgeS003G036082P01U = N3.frac (78287112879020505887) (41089250991964002500) := rfl
  have hInt2 : (41089250991964002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (41089250991964002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1688326547080614763438832255820006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78287112879020505887 : Int) * (78287112879020505887 : Int) * (1688326547080614763438832255820006250000 : Int) = (6128872042932498362021506457837401656769 : Int) * 41089250991964002500 * 41089250991964002500 := rfl
  have hBridge6 : (q11EdgeS003G036082P01U * q11EdgeS003G036082P01U) = N3.frac (6128872042932498362021506457837401656769) (1688326547080614763438832255820006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P01U ^ 2) = (q11EdgeS003G036082P01U * q11EdgeS003G036082P01U) := pow_two q11EdgeS003G036082P01U
  have hBridge8 : (q11EdgeS003G036082P01U ^ 2) = N3.frac (6128872042932498362021506457837401656769) (1688326547080614763438832255820006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082Y = N3.frac (8150339286250000) (16435700396785601) := rfl
  have hInt10 : (16435700396785601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (16435700396785601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (270132247532898362150213160931201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8150339286250000 : Int) * (8150339286250000 : Int) * (270132247532898362150213160931201 : Int) = (66428030480990159439062500000000 : Int) * 16435700396785601 * 16435700396785601 := rfl
  have hBridge14 : (q11EdgeS003G036082Y * q11EdgeS003G036082Y) = N3.frac (66428030480990159439062500000000) (270132247532898362150213160931201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G036082Y ^ 2) = (q11EdgeS003G036082Y * q11EdgeS003G036082Y) := pow_two q11EdgeS003G036082Y
  have hBridge16 : (q11EdgeS003G036082Y ^ 2) = N3.frac (66428030480990159439062500000000) (270132247532898362150213160931201) := hBridge15.trans hBridge14
  have hInt17 : (1688326547080614763438832255820006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (270132247532898362150213160931201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1688326547080614763438832255820006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((6128872042932498362021506457837401656769 : Int) * 270132247532898362150213160931201 + (66428030480990159439062500000000 : Int) * 1688326547080614763438832255820006250000) * (1688326547080614763438832255820006250000 : Int) = (6544047233438686858515647082837401656769 : Int) * 1688326547080614763438832255820006250000 * 270132247532898362150213160931201 := rfl
  have hBridge21 : ((q11EdgeS003G036082P01U ^ 2) + (q11EdgeS003G036082Y ^ 2)) = N3.frac (6544047233438686858515647082837401656769) (1688326547080614763438832255820006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G036082P01LogArgument = N3.frac (6544047233438686858515647082837401656769) (1688326547080614763438832255820006250000) := rfl
  have hInt23 : (1688326547080614763438832255820006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1688326547080614763438832255820006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6544047233438686858515647082837401656769 : Int) * 1688326547080614763438832255820006250000 = (6544047233438686858515647082837401656769 : Int) * 1688326547080614763438832255820006250000 := rfl
  have hBridge26 : ((q11EdgeS003G036082P01U ^ 2) + (q11EdgeS003G036082Y ^ 2)) = q11EdgeS003G036082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G036082P01AtanArgument_exact : q11EdgeS003G036082P01U / q11EdgeS003G036082Y = q11EdgeS003G036082P01AtanArgument := by
  have hBridge1 : q11EdgeS003G036082P01U = N3.frac (78287112879020505887) (41089250991964002500) := rfl
  have hBridge2 : q11EdgeS003G036082Y = N3.frac (8150339286250000) (16435700396785601) := rfl
  have hInt3 : (41089250991964002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (16435700396785601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2910835459375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8150339286250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (78287112879020505887 : Int) * 16435700396785601 * (2910835459375000000 : Int) = (11183873268431500841 : Int) * 41089250991964002500 * (8150339286250000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G036082P01U / q11EdgeS003G036082Y) = N3.frac (11183873268431500841) (2910835459375000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G036082P01AtanArgument = N3.frac (11183873268431500841) (2910835459375000000) := rfl
  have hInt10 : (2910835459375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2910835459375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (11183873268431500841 : Int) * 2910835459375000000 = (11183873268431500841 : Int) * 2910835459375000000 := rfl
  have hBridge13 : (q11EdgeS003G036082P01U / q11EdgeS003G036082Y) = q11EdgeS003G036082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G036082P01LogK : Int := 2
def q11EdgeS003G036082P01LogDown : Rat := ((1065441996147 : Rat) / 1099511627776)
def q11EdgeS003G036082P01LogUp : Rat := ((266360499037 : Rat) / 274877906944)
def q11EdgeS003G036082P01LogY : Rat := ((-34069631629 : Rat) / 2164953623923)
theorem q11EdgeS003G036082P01LogK_exact : logRed q11EdgeS003G036082P01LogArgument = q11EdgeS003G036082P01LogK := by
  have hBridge1 : q11EdgeS003G036082P01LogArgument = N3.frac (6544047233438686858515647082837401656769) (1688326547080614763438832255820006250000) := rfl
  have hInt2 : (1688326547080614763438832255820006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-231513063143287023524417785197201832671 : Int) * 6544047233438686858515647082837401656769 + (897357459069441030303529754132140918162 : Int) * 1688326547080614763438832255820006250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G036082P01LogArgument.num = (6544047233438686858515647082837401656769 : Int) ∧ q11EdgeS003G036082P01LogArgument.den = (1688326547080614763438832255820006250000 : Nat) := N3.canonical hInt2 (-231513063143287023524417785197201832671) (897357459069441030303529754132140918162) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 6544047233438686858515647082837401656769 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (6544047233438686858515647082837401656769 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 6544047233438686858515647082837401656769 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 1688326547080614763438832255820006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1688326547080614763438832255820006250000 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1688326547080614763438832255820006250000 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1688326547080614763438832255820006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6544047233438686858515647082837401656769 : Int) * 1 * (6753306188322459053755329023280025000000 : Int) = (6544047233438686858515647082837401656769 : Int) * 1688326547080614763438832255820006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G036082P01LogArgument / pow2z (2 : Int)) = N3.frac (6544047233438686858515647082837401656769) (6753306188322459053755329023280025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (6753306188322459053755329023280025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6753306188322459053755329023280024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (6544047233438686858515647082837401656769 : Int) * 3 ≤ (4 : Int) * 6753306188322459053755329023280025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7381083052973775639474374844607895029693 rfl
  have hBridge42 : (q11EdgeS003G036082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6753306188322459053755329023280025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6753306188322459053755329023280024999999 rfl
  have hInt45 : (2 : Int) * 6753306188322459053755329023280025000000 ≤ (6544047233438686858515647082837401656769 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6125529323671142468036283201952154970307 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G036082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (132 : Int) - 130 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G036082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G036082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 6544047233438686858515647082837401656769 : Int) - (Nat.log2 1688326547080614763438832255820006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G036082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G036082P01LogDown_exact : rdn (q11EdgeS003G036082P01LogArgument / pow2z q11EdgeS003G036082P01LogK) = q11EdgeS003G036082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G036082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G036082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G036082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P01LogArgument = N3.frac (6544047233438686858515647082837401656769) (1688326547080614763438832255820006250000) := rfl
  have hInt10 : (1688326547080614763438832255820006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6544047233438686858515647082837401656769 : Int) * 1 * (6753306188322459053755329023280025000000 : Int) = (6544047233438686858515647082837401656769 : Int) * 1688326547080614763438832255820006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082P01LogArgument / pow2z q11EdgeS003G036082P01LogK) = N3.frac (6544047233438686858515647082837401656769) (6753306188322459053755329023280025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6753306188322459053755329023280025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1065441996147 : Int) * 6753306188322459053755329023280025000000 ≤ (6544047233438686858515647082837401656769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3031370153728400114263739016338763815744 rfl
  have hInt18 : (6544047233438686858515647082837401656769 : Int) * 1099511627776 < ((1065441996147 : Int)+1) * 6753306188322459053755329023280025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3721936034594058939491590006941261184255 rfl
  have hBridge19 : (rdn (q11EdgeS003G036082P01LogArgument / pow2z q11EdgeS003G036082P01LogK)) = N3.frac (1065441996147) 1099511627776 := root129_rdn_cert (1065441996147 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G036082P01LogDown = N3.frac (1065441996147) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1065441996147 : Int) * 1099511627776 = (1065441996147 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G036082P01LogArgument / pow2z q11EdgeS003G036082P01LogK)) = q11EdgeS003G036082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G036082P01LogUp_exact : rup (q11EdgeS003G036082P01LogArgument / pow2z q11EdgeS003G036082P01LogK) = q11EdgeS003G036082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G036082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G036082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G036082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P01LogArgument = N3.frac (6544047233438686858515647082837401656769) (1688326547080614763438832255820006250000) := rfl
  have hInt10 : (1688326547080614763438832255820006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6544047233438686858515647082837401656769 : Int) * 1 * (6753306188322459053755329023280025000000 : Int) = (6544047233438686858515647082837401656769 : Int) * 1688326547080614763438832255820006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082P01LogArgument / pow2z q11EdgeS003G036082P01LogK) = N3.frac (6544047233438686858515647082837401656769) (6753306188322459053755329023280025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6753306188322459053755329023280025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1065441996148 : Int)-1) * 6753306188322459053755329023280025000000 < (6544047233438686858515647082837401656769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3031370153728400114263739016338763815743 rfl
  have hInt18 : (6544047233438686858515647082837401656769 : Int) * 1099511627776 ≤ (1065441996148 : Int) * 6753306188322459053755329023280025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3721936034594058939491590006941261184256 rfl
  have hBridge19 : (rup (q11EdgeS003G036082P01LogArgument / pow2z q11EdgeS003G036082P01LogK)) = N3.frac (1065441996148) 1099511627776 := root129_rup_cert (1065441996148 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G036082P01LogUp = N3.frac (266360499037) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1065441996148 : Int) * 274877906944 = (266360499037 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G036082P01LogArgument / pow2z q11EdgeS003G036082P01LogK)) = q11EdgeS003G036082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G036082P01LogY_exact : logCoordinate q11EdgeS003G036082P01LogDown = q11EdgeS003G036082P01LogY := by
  have hBridge1 : q11EdgeS003G036082P01LogDown = N3.frac (1065441996147) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1065441996147 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-34069631629 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G036082P01LogDown - (1 : Rat)) = N3.frac (-34069631629) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1065441996147 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2164953623923 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G036082P01LogDown + (1 : Rat)) = N3.frac (2164953623923) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2164953623923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2164953623923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-34069631629 : Int) * 1099511627776 * (2164953623923 : Int) = (-34069631629 : Int) * 1099511627776 * (2164953623923 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G036082P01LogDown - (1 : Rat)) / (q11EdgeS003G036082P01LogDown + (1 : Rat))) = N3.frac (-34069631629) (2164953623923) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G036082P01LogDown = ((q11EdgeS003G036082P01LogDown - (1 : Rat)) / (q11EdgeS003G036082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G036082P01LogDown = N3.frac (-34069631629) (2164953623923) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G036082P01LogY = N3.frac (-34069631629) (2164953623923) := rfl
  have hInt23 : (2164953623923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2164953623923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-34069631629 : Int) * 2164953623923 = (-34069631629 : Int) * 2164953623923 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G036082P01LogDown = q11EdgeS003G036082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G036082P01LogH0 : Rat := ((712577959231234345687682018862701170100347826451126136228434567519799999134109803621784536271539209081204255717489371987733732 : Rat) / 712519132123808315724840320681153109463427462351609622856241705931167007660693395647185368103239941787221626516608854736004435)
def q11EdgeS003G036082P01LogH1 : Rat := ((50680701617790872952355646286885121979795843096805155737199570986442410211223320764401310993454741417 : Rat) / 152019512311426998000102071250383116243577018210810849021180705270924550837679884265871330512632079515)
def q11EdgeS003G036082P01LogH2 : Rat := ((6487971998131313365183040204962552414956575317586638923506138234625944582432 : Rat) / 32434121529509316611030214989127246642412319967799426420001440547371560208035)
def q11EdgeS003G036082P01LogH3 : Rat := ((197751852759217734275085572788166373019990700061565 : Rat) / 1383996334938781611657063530693352842179577077457583)
def q11EdgeS003G036082P01LogH4 : Rat := ((4687973889936787046522908 : Rat) / 42183217743635974661189361)
def q11EdgeS003G036082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G036082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G036082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G036082P01LogP1 : Rat := ((1160739799335757193641 : Rat) / 4687024193737330517909929)
def q11EdgeS003G036082P01LogP2 : Rat := ((1347316881762013876032049729399679970836881 : Rat) / 21968195792679073200905770328465918129834556785041)
def q11EdgeS003G036082P01LogP3 : Rat := ((1563884326978118087466209114714410809729717112378626886741473721 : Rat) / 102965465173045449558826079330562687753689904659680718793655366817052572089)
def q11EdgeS003G036082P01LogP4 : Rat := ((1815262779880916479049108942168729694462464698004872019785355957598668046647509808161 : Rat) / 482601626385482533333657369048835289662149264161304282606922873875950955040253600844035969881371681)
def q11EdgeS003G036082P01LogP5 : Rat := ((2107047754860643774521027257838673520279943533125391374280526498475025014644922131277234871168159639104201 : Rat) / 2261965498805740684840762922797311458614055436036855945575370495019577802097439351260905930486476005673719449259075729320649)
def q11EdgeS003G036082P01LogP6 : Rat := ((2445734188167801368887717971308960767392742820658528766958839827042292184622829636073843198524137485987568272615908890933585841 : Rat) / 10601887018301635389861871837812772646037239388115868272912597089358339250337246907814989202413358560974172610165050988346832756648264705250541823921)
theorem q11EdgeS003G036082P01LogH6_exact : hsum (q11EdgeS003G036082P01LogY ^ 2) 6 0 = q11EdgeS003G036082P01LogH6 := by
  have hBridge1 : q11EdgeS003G036082P01LogY = N3.frac (-34069631629) (2164953623923) := rfl
  have hInt2 : (2164953623923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2164953623923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4687024193737330517909929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34069631629 : Int) * (-34069631629 : Int) * (4687024193737330517909929 : Int) = (1160739799335757193641 : Int) * 2164953623923 * 2164953623923 := rfl
  have hBridge6 : (q11EdgeS003G036082P01LogY * q11EdgeS003G036082P01LogY) = N3.frac (1160739799335757193641) (4687024193737330517909929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P01LogY ^ 2) = (q11EdgeS003G036082P01LogY * q11EdgeS003G036082P01LogY) := pow_two q11EdgeS003G036082P01LogY
  have hBridge8 : (q11EdgeS003G036082P01LogY ^ 2) = N3.frac (1160739799335757193641) (4687024193737330517909929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G036082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G036082P01LogH5_exact : hsum (q11EdgeS003G036082P01LogY ^ 2) 5 1 = q11EdgeS003G036082P01LogH5 := by
  have hBridge1 : q11EdgeS003G036082P01LogY = N3.frac (-34069631629) (2164953623923) := rfl
  have hInt2 : (2164953623923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2164953623923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4687024193737330517909929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34069631629 : Int) * (-34069631629 : Int) * (4687024193737330517909929 : Int) = (1160739799335757193641 : Int) * 2164953623923 * 2164953623923 := rfl
  have hBridge6 : (q11EdgeS003G036082P01LogY * q11EdgeS003G036082P01LogY) = N3.frac (1160739799335757193641) (4687024193737330517909929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P01LogY ^ 2) = (q11EdgeS003G036082P01LogY * q11EdgeS003G036082P01LogY) := pow_two q11EdgeS003G036082P01LogY
  have hBridge8 : (q11EdgeS003G036082P01LogY ^ 2) = N3.frac (1160739799335757193641) (4687024193737330517909929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4687024193737330517909929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1160739799335757193641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4687024193737330517909929 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G036082P01LogY ^ 2) * q11EdgeS003G036082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G036082P01LogY ^ 2) * q11EdgeS003G036082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G036082P01LogY ^ 2) * q11EdgeS003G036082P01LogH6)) = q11EdgeS003G036082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082P01LogY ^ 2) 5 0 q11EdgeS003G036082P01LogH6 q11EdgeS003G036082P01LogH5 q11EdgeS003G036082P01LogH6_exact hBridge32
theorem q11EdgeS003G036082P01LogH4_exact : hsum (q11EdgeS003G036082P01LogY ^ 2) 4 2 = q11EdgeS003G036082P01LogH4 := by
  have hBridge1 : q11EdgeS003G036082P01LogY = N3.frac (-34069631629) (2164953623923) := rfl
  have hInt2 : (2164953623923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2164953623923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4687024193737330517909929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34069631629 : Int) * (-34069631629 : Int) * (4687024193737330517909929 : Int) = (1160739799335757193641 : Int) * 2164953623923 * 2164953623923 := rfl
  have hBridge6 : (q11EdgeS003G036082P01LogY * q11EdgeS003G036082P01LogY) = N3.frac (1160739799335757193641) (4687024193737330517909929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P01LogY ^ 2) = (q11EdgeS003G036082P01LogY * q11EdgeS003G036082P01LogY) := pow_two q11EdgeS003G036082P01LogY
  have hBridge8 : (q11EdgeS003G036082P01LogY ^ 2) = N3.frac (1160739799335757193641) (4687024193737330517909929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P01LogH4 = N3.frac (4687973889936787046522908) (42183217743635974661189361) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4687024193737330517909929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4687024193737330517909929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1160739799335757193641 : Int) * (1 : Int) * (4687024193737330517909929 : Int) = (105521799939614290331 : Int) * 4687024193737330517909929 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G036082P01LogY ^ 2) * q11EdgeS003G036082P01LogH5) = N3.frac (105521799939614290331) (4687024193737330517909929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4687024193737330517909929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (42183217743635974661189361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4687024193737330517909929 + (105521799939614290331 : Int) * 9) * (42183217743635974661189361 : Int) = (4687973889936787046522908 : Int) * 9 * 4687024193737330517909929 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G036082P01LogY ^ 2) * q11EdgeS003G036082P01LogH5)) = N3.frac (4687973889936787046522908) (42183217743635974661189361) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42183217743635974661189361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42183217743635974661189361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4687973889936787046522908 : Int) * 42183217743635974661189361 = (4687973889936787046522908 : Int) * 42183217743635974661189361 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G036082P01LogY ^ 2) * q11EdgeS003G036082P01LogH5)) = q11EdgeS003G036082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082P01LogY ^ 2) 4 1 q11EdgeS003G036082P01LogH5 q11EdgeS003G036082P01LogH4 q11EdgeS003G036082P01LogH5_exact hBridge32
theorem q11EdgeS003G036082P01LogH3_exact : hsum (q11EdgeS003G036082P01LogY ^ 2) 3 3 = q11EdgeS003G036082P01LogH3 := by
  have hBridge1 : q11EdgeS003G036082P01LogY = N3.frac (-34069631629) (2164953623923) := rfl
  have hInt2 : (2164953623923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2164953623923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4687024193737330517909929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34069631629 : Int) * (-34069631629 : Int) * (4687024193737330517909929 : Int) = (1160739799335757193641 : Int) * 2164953623923 * 2164953623923 := rfl
  have hBridge6 : (q11EdgeS003G036082P01LogY * q11EdgeS003G036082P01LogY) = N3.frac (1160739799335757193641) (4687024193737330517909929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P01LogY ^ 2) = (q11EdgeS003G036082P01LogY * q11EdgeS003G036082P01LogY) := pow_two q11EdgeS003G036082P01LogY
  have hBridge8 : (q11EdgeS003G036082P01LogY ^ 2) = N3.frac (1160739799335757193641) (4687024193737330517909929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P01LogH3 = N3.frac (197751852759217734275085572788166373019990700061565) (1383996334938781611657063530693352842179577077457583) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082P01LogH4 = N3.frac (4687973889936787046522908) (42183217743635974661189361) := rfl
  have hInt19 : (4687024193737330517909929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (42183217743635974661189361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (197713762134111658808151932956193263168511011065369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1160739799335757193641 : Int) * (4687973889936787046522908 : Int) * (197713762134111658808151932956193263168511011065369 : Int) = (5441517872296495276234261710444264497098428028 : Int) * 4687024193737330517909929 * 42183217743635974661189361 := rfl
  have hBridge23 : ((q11EdgeS003G036082P01LogY ^ 2) * q11EdgeS003G036082P01LogH4) = N3.frac (5441517872296495276234261710444264497098428028) (197713762134111658808151932956193263168511011065369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (197713762134111658808151932956193263168511011065369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1383996334938781611657063530693352842179577077457583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 197713762134111658808151932956193263168511011065369 + (5441517872296495276234261710444264497098428028 : Int) * 7) * (1383996334938781611657063530693352842179577077457583 : Int) = (197751852759217734275085572788166373019990700061565 : Int) * 7 * 197713762134111658808151932956193263168511011065369 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G036082P01LogY ^ 2) * q11EdgeS003G036082P01LogH4)) = N3.frac (197751852759217734275085572788166373019990700061565) (1383996334938781611657063530693352842179577077457583) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1383996334938781611657063530693352842179577077457583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1383996334938781611657063530693352842179577077457583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (197751852759217734275085572788166373019990700061565 : Int) * 1383996334938781611657063530693352842179577077457583 = (197751852759217734275085572788166373019990700061565 : Int) * 1383996334938781611657063530693352842179577077457583 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G036082P01LogY ^ 2) * q11EdgeS003G036082P01LogH4)) = q11EdgeS003G036082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082P01LogY ^ 2) 3 2 q11EdgeS003G036082P01LogH4 q11EdgeS003G036082P01LogH3 q11EdgeS003G036082P01LogH4_exact hBridge32
theorem q11EdgeS003G036082P01LogH2_exact : hsum (q11EdgeS003G036082P01LogY ^ 2) 2 4 = q11EdgeS003G036082P01LogH2 := by
  have hBridge1 : q11EdgeS003G036082P01LogY = N3.frac (-34069631629) (2164953623923) := rfl
  have hInt2 : (2164953623923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2164953623923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4687024193737330517909929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34069631629 : Int) * (-34069631629 : Int) * (4687024193737330517909929 : Int) = (1160739799335757193641 : Int) * 2164953623923 * 2164953623923 := rfl
  have hBridge6 : (q11EdgeS003G036082P01LogY * q11EdgeS003G036082P01LogY) = N3.frac (1160739799335757193641) (4687024193737330517909929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P01LogY ^ 2) = (q11EdgeS003G036082P01LogY * q11EdgeS003G036082P01LogY) := pow_two q11EdgeS003G036082P01LogY
  have hBridge8 : (q11EdgeS003G036082P01LogY ^ 2) = N3.frac (1160739799335757193641) (4687024193737330517909929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P01LogH2 = N3.frac (6487971998131313365183040204962552414956575317586638923506138234625944582432) (32434121529509316611030214989127246642412319967799426420001440547371560208035) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082P01LogH3 = N3.frac (197751852759217734275085572788166373019990700061565) (1383996334938781611657063530693352842179577077457583) := rfl
  have hInt19 : (4687024193737330517909929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1383996334938781611657063530693352842179577077457583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6486824305901863322206042997825449328482463993559885284000288109474312041607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1160739799335757193641 : Int) * (197751852759217734275085572788166373019990700061565 : Int) * (6486824305901863322206042997825449328482463993559885284000288109474312041607 : Int) = (229538445890008595399441427420617294822264805350727901170025030326508165 : Int) * 4687024193737330517909929 * 1383996334938781611657063530693352842179577077457583 := rfl
  have hBridge23 : ((q11EdgeS003G036082P01LogY ^ 2) * q11EdgeS003G036082P01LogH3) = N3.frac (229538445890008595399441427420617294822264805350727901170025030326508165) (6486824305901863322206042997825449328482463993559885284000288109474312041607) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6486824305901863322206042997825449328482463993559885284000288109474312041607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32434121529509316611030214989127246642412319967799426420001440547371560208035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6486824305901863322206042997825449328482463993559885284000288109474312041607 + (229538445890008595399441427420617294822264805350727901170025030326508165 : Int) * 5) * (32434121529509316611030214989127246642412319967799426420001440547371560208035 : Int) = (6487971998131313365183040204962552414956575317586638923506138234625944582432 : Int) * 5 * 6486824305901863322206042997825449328482463993559885284000288109474312041607 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G036082P01LogY ^ 2) * q11EdgeS003G036082P01LogH3)) = N3.frac (6487971998131313365183040204962552414956575317586638923506138234625944582432) (32434121529509316611030214989127246642412319967799426420001440547371560208035) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32434121529509316611030214989127246642412319967799426420001440547371560208035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32434121529509316611030214989127246642412319967799426420001440547371560208035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6487971998131313365183040204962552414956575317586638923506138234625944582432 : Int) * 32434121529509316611030214989127246642412319967799426420001440547371560208035 = (6487971998131313365183040204962552414956575317586638923506138234625944582432 : Int) * 32434121529509316611030214989127246642412319967799426420001440547371560208035 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G036082P01LogY ^ 2) * q11EdgeS003G036082P01LogH3)) = q11EdgeS003G036082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082P01LogY ^ 2) 2 3 q11EdgeS003G036082P01LogH3 q11EdgeS003G036082P01LogH2 q11EdgeS003G036082P01LogH3_exact hBridge32
theorem q11EdgeS003G036082P01LogH1_exact : hsum (q11EdgeS003G036082P01LogY ^ 2) 1 5 = q11EdgeS003G036082P01LogH1 := by
  have hBridge1 : q11EdgeS003G036082P01LogY = N3.frac (-34069631629) (2164953623923) := rfl
  have hInt2 : (2164953623923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2164953623923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4687024193737330517909929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34069631629 : Int) * (-34069631629 : Int) * (4687024193737330517909929 : Int) = (1160739799335757193641 : Int) * 2164953623923 * 2164953623923 := rfl
  have hBridge6 : (q11EdgeS003G036082P01LogY * q11EdgeS003G036082P01LogY) = N3.frac (1160739799335757193641) (4687024193737330517909929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P01LogY ^ 2) = (q11EdgeS003G036082P01LogY * q11EdgeS003G036082P01LogY) := pow_two q11EdgeS003G036082P01LogY
  have hBridge8 : (q11EdgeS003G036082P01LogY ^ 2) = N3.frac (1160739799335757193641) (4687024193737330517909929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P01LogH1 = N3.frac (50680701617790872952355646286885121979795843096805155737199570986442410211223320764401310993454741417) (152019512311426998000102071250383116243577018210810849021180705270924550837679884265871330512632079515) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082P01LogH2 = N3.frac (6487971998131313365183040204962552414956575317586638923506138234625944582432) (32434121529509316611030214989127246642412319967799426420001440547371560208035) := rfl
  have hInt19 : (4687024193737330517909929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32434121529509316611030214989127246642412319967799426420001440547371560208035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (152019512311426998000102071250383116243577018210810849021180705270924550837679884265871330512632079515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1160739799335757193641 : Int) * (6487971998131313365183040204962552414956575317586638923506138234625944582432 : Int) * (152019512311426998000102071250383116243577018210810849021180705270924550837679884265871330512632079515 : Int) = (7530847315206952321622536757416565270170359868206063472669229467559931996692675777534155910714912 : Int) * 4687024193737330517909929 * 32434121529509316611030214989127246642412319967799426420001440547371560208035 := rfl
  have hBridge23 : ((q11EdgeS003G036082P01LogY ^ 2) * q11EdgeS003G036082P01LogH2) = N3.frac (7530847315206952321622536757416565270170359868206063472669229467559931996692675777534155910714912) (152019512311426998000102071250383116243577018210810849021180705270924550837679884265871330512632079515) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (152019512311426998000102071250383116243577018210810849021180705270924550837679884265871330512632079515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (152019512311426998000102071250383116243577018210810849021180705270924550837679884265871330512632079515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 152019512311426998000102071250383116243577018210810849021180705270924550837679884265871330512632079515 + (7530847315206952321622536757416565270170359868206063472669229467559931996692675777534155910714912 : Int) * 3) * (152019512311426998000102071250383116243577018210810849021180705270924550837679884265871330512632079515 : Int) = (50680701617790872952355646286885121979795843096805155737199570986442410211223320764401310993454741417 : Int) * 3 * 152019512311426998000102071250383116243577018210810849021180705270924550837679884265871330512632079515 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G036082P01LogY ^ 2) * q11EdgeS003G036082P01LogH2)) = N3.frac (50680701617790872952355646286885121979795843096805155737199570986442410211223320764401310993454741417) (152019512311426998000102071250383116243577018210810849021180705270924550837679884265871330512632079515) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (152019512311426998000102071250383116243577018210810849021180705270924550837679884265871330512632079515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (152019512311426998000102071250383116243577018210810849021180705270924550837679884265871330512632079515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50680701617790872952355646286885121979795843096805155737199570986442410211223320764401310993454741417 : Int) * 152019512311426998000102071250383116243577018210810849021180705270924550837679884265871330512632079515 = (50680701617790872952355646286885121979795843096805155737199570986442410211223320764401310993454741417 : Int) * 152019512311426998000102071250383116243577018210810849021180705270924550837679884265871330512632079515 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G036082P01LogY ^ 2) * q11EdgeS003G036082P01LogH2)) = q11EdgeS003G036082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082P01LogY ^ 2) 1 4 q11EdgeS003G036082P01LogH2 q11EdgeS003G036082P01LogH1 q11EdgeS003G036082P01LogH2_exact hBridge32
theorem q11EdgeS003G036082P01LogH0_exact : hsum (q11EdgeS003G036082P01LogY ^ 2) 0 6 = q11EdgeS003G036082P01LogH0 := by
  have hBridge1 : q11EdgeS003G036082P01LogY = N3.frac (-34069631629) (2164953623923) := rfl
  have hInt2 : (2164953623923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2164953623923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4687024193737330517909929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34069631629 : Int) * (-34069631629 : Int) * (4687024193737330517909929 : Int) = (1160739799335757193641 : Int) * 2164953623923 * 2164953623923 := rfl
  have hBridge6 : (q11EdgeS003G036082P01LogY * q11EdgeS003G036082P01LogY) = N3.frac (1160739799335757193641) (4687024193737330517909929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P01LogY ^ 2) = (q11EdgeS003G036082P01LogY * q11EdgeS003G036082P01LogY) := pow_two q11EdgeS003G036082P01LogY
  have hBridge8 : (q11EdgeS003G036082P01LogY ^ 2) = N3.frac (1160739799335757193641) (4687024193737330517909929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P01LogH0 = N3.frac (712577959231234345687682018862701170100347826451126136228434567519799999134109803621784536271539209081204255717489371987733732) (712519132123808315724840320681153109463427462351609622856241705931167007660693395647185368103239941787221626516608854736004435) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082P01LogH1 = N3.frac (50680701617790872952355646286885121979795843096805155737199570986442410211223320764401310993454741417) (152019512311426998000102071250383116243577018210810849021180705270924550837679884265871330512632079515) := rfl
  have hInt19 : (4687024193737330517909929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (152019512311426998000102071250383116243577018210810849021180705270924550837679884265871330512632079515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (712519132123808315724840320681153109463427462351609622856241705931167007660693395647185368103239941787221626516608854736004435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1160739799335757193641 : Int) * (50680701617790872952355646286885121979795843096805155737199570986442410211223320764401310993454741417 : Int) * (712519132123808315724840320681153109463427462351609622856241705931167007660693395647185368103239941787221626516608854736004435 : Int) = (58827107426029962841698181548060636920364099516513372192861588632991473416407974599168168299267293982629200880517251729297 : Int) * 4687024193737330517909929 * 152019512311426998000102071250383116243577018210810849021180705270924550837679884265871330512632079515 := rfl
  have hBridge23 : ((q11EdgeS003G036082P01LogY ^ 2) * q11EdgeS003G036082P01LogH1) = N3.frac (58827107426029962841698181548060636920364099516513372192861588632991473416407974599168168299267293982629200880517251729297) (712519132123808315724840320681153109463427462351609622856241705931167007660693395647185368103239941787221626516608854736004435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (712519132123808315724840320681153109463427462351609622856241705931167007660693395647185368103239941787221626516608854736004435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (712519132123808315724840320681153109463427462351609622856241705931167007660693395647185368103239941787221626516608854736004435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 712519132123808315724840320681153109463427462351609622856241705931167007660693395647185368103239941787221626516608854736004435 + (58827107426029962841698181548060636920364099516513372192861588632991473416407974599168168299267293982629200880517251729297 : Int) * 1) * (712519132123808315724840320681153109463427462351609622856241705931167007660693395647185368103239941787221626516608854736004435 : Int) = (712577959231234345687682018862701170100347826451126136228434567519799999134109803621784536271539209081204255717489371987733732 : Int) * 1 * 712519132123808315724840320681153109463427462351609622856241705931167007660693395647185368103239941787221626516608854736004435 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G036082P01LogY ^ 2) * q11EdgeS003G036082P01LogH1)) = N3.frac (712577959231234345687682018862701170100347826451126136228434567519799999134109803621784536271539209081204255717489371987733732) (712519132123808315724840320681153109463427462351609622856241705931167007660693395647185368103239941787221626516608854736004435) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (712519132123808315724840320681153109463427462351609622856241705931167007660693395647185368103239941787221626516608854736004435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (712519132123808315724840320681153109463427462351609622856241705931167007660693395647185368103239941787221626516608854736004435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (712577959231234345687682018862701170100347826451126136228434567519799999134109803621784536271539209081204255717489371987733732 : Int) * 712519132123808315724840320681153109463427462351609622856241705931167007660693395647185368103239941787221626516608854736004435 = (712577959231234345687682018862701170100347826451126136228434567519799999134109803621784536271539209081204255717489371987733732 : Int) * 712519132123808315724840320681153109463427462351609622856241705931167007660693395647185368103239941787221626516608854736004435 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G036082P01LogY ^ 2) * q11EdgeS003G036082P01LogH1)) = q11EdgeS003G036082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082P01LogY ^ 2) 0 5 q11EdgeS003G036082P01LogH1 q11EdgeS003G036082P01LogH0 q11EdgeS003G036082P01LogH1_exact hBridge32
theorem q11EdgeS003G036082P01LogP0_exact : (q11EdgeS003G036082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G036082P01LogP0 := by
  have hBridge1 : q11EdgeS003G036082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G036082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G036082P01LogP1_exact : (q11EdgeS003G036082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G036082P01LogP1 := by
  have hBridge1 : q11EdgeS003G036082P01LogP1 = N3.frac (1160739799335757193641) (4687024193737330517909929) := rfl
  have hBridge2 : q11EdgeS003G036082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G036082P01LogY = N3.frac (-34069631629) (2164953623923) := rfl
  have hInt4 : (2164953623923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2164953623923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4687024193737330517909929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34069631629 : Int) * (-34069631629 : Int) * (4687024193737330517909929 : Int) = (1160739799335757193641 : Int) * 2164953623923 * 2164953623923 := rfl
  have hBridge8 : (q11EdgeS003G036082P01LogY * q11EdgeS003G036082P01LogY) = N3.frac (1160739799335757193641) (4687024193737330517909929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P01LogY ^ 2) = (q11EdgeS003G036082P01LogY * q11EdgeS003G036082P01LogY) := pow_two q11EdgeS003G036082P01LogY
  have hBridge10 : (q11EdgeS003G036082P01LogY ^ 2) = N3.frac (1160739799335757193641) (4687024193737330517909929) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4687024193737330517909929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4687024193737330517909929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1160739799335757193641 : Int) * (4687024193737330517909929 : Int) = (1160739799335757193641 : Int) * 1 * 4687024193737330517909929 := rfl
  have hBridge15 : (q11EdgeS003G036082P01LogP0 * (q11EdgeS003G036082P01LogY ^ 2)) = N3.frac (1160739799335757193641) (4687024193737330517909929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4687024193737330517909929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4687024193737330517909929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1160739799335757193641 : Int) * 4687024193737330517909929 = (1160739799335757193641 : Int) * 4687024193737330517909929 := rfl
  have hBridge19 : (q11EdgeS003G036082P01LogP0 * (q11EdgeS003G036082P01LogY ^ 2)) = q11EdgeS003G036082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P01LogY ^ 2) 0 q11EdgeS003G036082P01LogP0 q11EdgeS003G036082P01LogP1 q11EdgeS003G036082P01LogP0_exact hBridge19
theorem q11EdgeS003G036082P01LogP2_exact : (q11EdgeS003G036082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G036082P01LogP2 := by
  have hBridge1 : q11EdgeS003G036082P01LogP2 = N3.frac (1347316881762013876032049729399679970836881) (21968195792679073200905770328465918129834556785041) := rfl
  have hBridge2 : q11EdgeS003G036082P01LogP1 = N3.frac (1160739799335757193641) (4687024193737330517909929) := rfl
  have hBridge3 : q11EdgeS003G036082P01LogY = N3.frac (-34069631629) (2164953623923) := rfl
  have hInt4 : (2164953623923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2164953623923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4687024193737330517909929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34069631629 : Int) * (-34069631629 : Int) * (4687024193737330517909929 : Int) = (1160739799335757193641 : Int) * 2164953623923 * 2164953623923 := rfl
  have hBridge8 : (q11EdgeS003G036082P01LogY * q11EdgeS003G036082P01LogY) = N3.frac (1160739799335757193641) (4687024193737330517909929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P01LogY ^ 2) = (q11EdgeS003G036082P01LogY * q11EdgeS003G036082P01LogY) := pow_two q11EdgeS003G036082P01LogY
  have hBridge10 : (q11EdgeS003G036082P01LogY ^ 2) = N3.frac (1160739799335757193641) (4687024193737330517909929) := hBridge9.trans hBridge8
  have hInt11 : (4687024193737330517909929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4687024193737330517909929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21968195792679073200905770328465918129834556785041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1160739799335757193641 : Int) * (1160739799335757193641 : Int) * (21968195792679073200905770328465918129834556785041 : Int) = (1347316881762013876032049729399679970836881 : Int) * 4687024193737330517909929 * 4687024193737330517909929 := rfl
  have hBridge15 : (q11EdgeS003G036082P01LogP1 * (q11EdgeS003G036082P01LogY ^ 2)) = N3.frac (1347316881762013876032049729399679970836881) (21968195792679073200905770328465918129834556785041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21968195792679073200905770328465918129834556785041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21968195792679073200905770328465918129834556785041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1347316881762013876032049729399679970836881 : Int) * 21968195792679073200905770328465918129834556785041 = (1347316881762013876032049729399679970836881 : Int) * 21968195792679073200905770328465918129834556785041 := rfl
  have hBridge19 : (q11EdgeS003G036082P01LogP1 * (q11EdgeS003G036082P01LogY ^ 2)) = q11EdgeS003G036082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P01LogY ^ 2) 1 q11EdgeS003G036082P01LogP1 q11EdgeS003G036082P01LogP2 q11EdgeS003G036082P01LogP1_exact hBridge19
theorem q11EdgeS003G036082P01LogP3_exact : (q11EdgeS003G036082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G036082P01LogP3 := by
  have hBridge1 : q11EdgeS003G036082P01LogP3 = N3.frac (1563884326978118087466209114714410809729717112378626886741473721) (102965465173045449558826079330562687753689904659680718793655366817052572089) := rfl
  have hBridge2 : q11EdgeS003G036082P01LogP2 = N3.frac (1347316881762013876032049729399679970836881) (21968195792679073200905770328465918129834556785041) := rfl
  have hBridge3 : q11EdgeS003G036082P01LogY = N3.frac (-34069631629) (2164953623923) := rfl
  have hInt4 : (2164953623923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2164953623923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4687024193737330517909929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34069631629 : Int) * (-34069631629 : Int) * (4687024193737330517909929 : Int) = (1160739799335757193641 : Int) * 2164953623923 * 2164953623923 := rfl
  have hBridge8 : (q11EdgeS003G036082P01LogY * q11EdgeS003G036082P01LogY) = N3.frac (1160739799335757193641) (4687024193737330517909929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P01LogY ^ 2) = (q11EdgeS003G036082P01LogY * q11EdgeS003G036082P01LogY) := pow_two q11EdgeS003G036082P01LogY
  have hBridge10 : (q11EdgeS003G036082P01LogY ^ 2) = N3.frac (1160739799335757193641) (4687024193737330517909929) := hBridge9.trans hBridge8
  have hInt11 : (21968195792679073200905770328465918129834556785041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4687024193737330517909929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (102965465173045449558826079330562687753689904659680718793655366817052572089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1347316881762013876032049729399679970836881 : Int) * (1160739799335757193641 : Int) * (102965465173045449558826079330562687753689904659680718793655366817052572089 : Int) = (1563884326978118087466209114714410809729717112378626886741473721 : Int) * 21968195792679073200905770328465918129834556785041 * 4687024193737330517909929 := rfl
  have hBridge15 : (q11EdgeS003G036082P01LogP2 * (q11EdgeS003G036082P01LogY ^ 2)) = N3.frac (1563884326978118087466209114714410809729717112378626886741473721) (102965465173045449558826079330562687753689904659680718793655366817052572089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (102965465173045449558826079330562687753689904659680718793655366817052572089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (102965465173045449558826079330562687753689904659680718793655366817052572089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1563884326978118087466209114714410809729717112378626886741473721 : Int) * 102965465173045449558826079330562687753689904659680718793655366817052572089 = (1563884326978118087466209114714410809729717112378626886741473721 : Int) * 102965465173045449558826079330562687753689904659680718793655366817052572089 := rfl
  have hBridge19 : (q11EdgeS003G036082P01LogP2 * (q11EdgeS003G036082P01LogY ^ 2)) = q11EdgeS003G036082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P01LogY ^ 2) 2 q11EdgeS003G036082P01LogP2 q11EdgeS003G036082P01LogP3 q11EdgeS003G036082P01LogP2_exact hBridge19
theorem q11EdgeS003G036082P01LogP4_exact : (q11EdgeS003G036082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G036082P01LogP4 := by
  have hBridge1 : q11EdgeS003G036082P01LogP4 = N3.frac (1815262779880916479049108942168729694462464698004872019785355957598668046647509808161) (482601626385482533333657369048835289662149264161304282606922873875950955040253600844035969881371681) := rfl
  have hBridge2 : q11EdgeS003G036082P01LogP3 = N3.frac (1563884326978118087466209114714410809729717112378626886741473721) (102965465173045449558826079330562687753689904659680718793655366817052572089) := rfl
  have hBridge3 : q11EdgeS003G036082P01LogY = N3.frac (-34069631629) (2164953623923) := rfl
  have hInt4 : (2164953623923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2164953623923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4687024193737330517909929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34069631629 : Int) * (-34069631629 : Int) * (4687024193737330517909929 : Int) = (1160739799335757193641 : Int) * 2164953623923 * 2164953623923 := rfl
  have hBridge8 : (q11EdgeS003G036082P01LogY * q11EdgeS003G036082P01LogY) = N3.frac (1160739799335757193641) (4687024193737330517909929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P01LogY ^ 2) = (q11EdgeS003G036082P01LogY * q11EdgeS003G036082P01LogY) := pow_two q11EdgeS003G036082P01LogY
  have hBridge10 : (q11EdgeS003G036082P01LogY ^ 2) = N3.frac (1160739799335757193641) (4687024193737330517909929) := hBridge9.trans hBridge8
  have hInt11 : (102965465173045449558826079330562687753689904659680718793655366817052572089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4687024193737330517909929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (482601626385482533333657369048835289662149264161304282606922873875950955040253600844035969881371681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1563884326978118087466209114714410809729717112378626886741473721 : Int) * (1160739799335757193641 : Int) * (482601626385482533333657369048835289662149264161304282606922873875950955040253600844035969881371681 : Int) = (1815262779880916479049108942168729694462464698004872019785355957598668046647509808161 : Int) * 102965465173045449558826079330562687753689904659680718793655366817052572089 * 4687024193737330517909929 := rfl
  have hBridge15 : (q11EdgeS003G036082P01LogP3 * (q11EdgeS003G036082P01LogY ^ 2)) = N3.frac (1815262779880916479049108942168729694462464698004872019785355957598668046647509808161) (482601626385482533333657369048835289662149264161304282606922873875950955040253600844035969881371681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (482601626385482533333657369048835289662149264161304282606922873875950955040253600844035969881371681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (482601626385482533333657369048835289662149264161304282606922873875950955040253600844035969881371681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1815262779880916479049108942168729694462464698004872019785355957598668046647509808161 : Int) * 482601626385482533333657369048835289662149264161304282606922873875950955040253600844035969881371681 = (1815262779880916479049108942168729694462464698004872019785355957598668046647509808161 : Int) * 482601626385482533333657369048835289662149264161304282606922873875950955040253600844035969881371681 := rfl
  have hBridge19 : (q11EdgeS003G036082P01LogP3 * (q11EdgeS003G036082P01LogY ^ 2)) = q11EdgeS003G036082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P01LogY ^ 2) 3 q11EdgeS003G036082P01LogP3 q11EdgeS003G036082P01LogP4 q11EdgeS003G036082P01LogP3_exact hBridge19
theorem q11EdgeS003G036082P01LogP5_exact : (q11EdgeS003G036082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G036082P01LogP5 := by
  have hBridge1 : q11EdgeS003G036082P01LogP5 = N3.frac (2107047754860643774521027257838673520279943533125391374280526498475025014644922131277234871168159639104201) (2261965498805740684840762922797311458614055436036855945575370495019577802097439351260905930486476005673719449259075729320649) := rfl
  have hBridge2 : q11EdgeS003G036082P01LogP4 = N3.frac (1815262779880916479049108942168729694462464698004872019785355957598668046647509808161) (482601626385482533333657369048835289662149264161304282606922873875950955040253600844035969881371681) := rfl
  have hBridge3 : q11EdgeS003G036082P01LogY = N3.frac (-34069631629) (2164953623923) := rfl
  have hInt4 : (2164953623923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2164953623923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4687024193737330517909929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34069631629 : Int) * (-34069631629 : Int) * (4687024193737330517909929 : Int) = (1160739799335757193641 : Int) * 2164953623923 * 2164953623923 := rfl
  have hBridge8 : (q11EdgeS003G036082P01LogY * q11EdgeS003G036082P01LogY) = N3.frac (1160739799335757193641) (4687024193737330517909929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P01LogY ^ 2) = (q11EdgeS003G036082P01LogY * q11EdgeS003G036082P01LogY) := pow_two q11EdgeS003G036082P01LogY
  have hBridge10 : (q11EdgeS003G036082P01LogY ^ 2) = N3.frac (1160739799335757193641) (4687024193737330517909929) := hBridge9.trans hBridge8
  have hInt11 : (482601626385482533333657369048835289662149264161304282606922873875950955040253600844035969881371681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4687024193737330517909929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2261965498805740684840762922797311458614055436036855945575370495019577802097439351260905930486476005673719449259075729320649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1815262779880916479049108942168729694462464698004872019785355957598668046647509808161 : Int) * (1160739799335757193641 : Int) * (2261965498805740684840762922797311458614055436036855945575370495019577802097439351260905930486476005673719449259075729320649 : Int) = (2107047754860643774521027257838673520279943533125391374280526498475025014644922131277234871168159639104201 : Int) * 482601626385482533333657369048835289662149264161304282606922873875950955040253600844035969881371681 * 4687024193737330517909929 := rfl
  have hBridge15 : (q11EdgeS003G036082P01LogP4 * (q11EdgeS003G036082P01LogY ^ 2)) = N3.frac (2107047754860643774521027257838673520279943533125391374280526498475025014644922131277234871168159639104201) (2261965498805740684840762922797311458614055436036855945575370495019577802097439351260905930486476005673719449259075729320649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2261965498805740684840762922797311458614055436036855945575370495019577802097439351260905930486476005673719449259075729320649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2261965498805740684840762922797311458614055436036855945575370495019577802097439351260905930486476005673719449259075729320649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2107047754860643774521027257838673520279943533125391374280526498475025014644922131277234871168159639104201 : Int) * 2261965498805740684840762922797311458614055436036855945575370495019577802097439351260905930486476005673719449259075729320649 = (2107047754860643774521027257838673520279943533125391374280526498475025014644922131277234871168159639104201 : Int) * 2261965498805740684840762922797311458614055436036855945575370495019577802097439351260905930486476005673719449259075729320649 := rfl
  have hBridge19 : (q11EdgeS003G036082P01LogP4 * (q11EdgeS003G036082P01LogY ^ 2)) = q11EdgeS003G036082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P01LogY ^ 2) 4 q11EdgeS003G036082P01LogP4 q11EdgeS003G036082P01LogP5 q11EdgeS003G036082P01LogP4_exact hBridge19
theorem q11EdgeS003G036082P01LogP6_exact : (q11EdgeS003G036082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G036082P01LogP6 := by
  have hBridge1 : q11EdgeS003G036082P01LogP6 = N3.frac (2445734188167801368887717971308960767392742820658528766958839827042292184622829636073843198524137485987568272615908890933585841) (10601887018301635389861871837812772646037239388115868272912597089358339250337246907814989202413358560974172610165050988346832756648264705250541823921) := rfl
  have hBridge2 : q11EdgeS003G036082P01LogP5 = N3.frac (2107047754860643774521027257838673520279943533125391374280526498475025014644922131277234871168159639104201) (2261965498805740684840762922797311458614055436036855945575370495019577802097439351260905930486476005673719449259075729320649) := rfl
  have hBridge3 : q11EdgeS003G036082P01LogY = N3.frac (-34069631629) (2164953623923) := rfl
  have hInt4 : (2164953623923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2164953623923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4687024193737330517909929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34069631629 : Int) * (-34069631629 : Int) * (4687024193737330517909929 : Int) = (1160739799335757193641 : Int) * 2164953623923 * 2164953623923 := rfl
  have hBridge8 : (q11EdgeS003G036082P01LogY * q11EdgeS003G036082P01LogY) = N3.frac (1160739799335757193641) (4687024193737330517909929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P01LogY ^ 2) = (q11EdgeS003G036082P01LogY * q11EdgeS003G036082P01LogY) := pow_two q11EdgeS003G036082P01LogY
  have hBridge10 : (q11EdgeS003G036082P01LogY ^ 2) = N3.frac (1160739799335757193641) (4687024193737330517909929) := hBridge9.trans hBridge8
  have hInt11 : (2261965498805740684840762922797311458614055436036855945575370495019577802097439351260905930486476005673719449259075729320649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4687024193737330517909929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10601887018301635389861871837812772646037239388115868272912597089358339250337246907814989202413358560974172610165050988346832756648264705250541823921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2107047754860643774521027257838673520279943533125391374280526498475025014644922131277234871168159639104201 : Int) * (1160739799335757193641 : Int) * (10601887018301635389861871837812772646037239388115868272912597089358339250337246907814989202413358560974172610165050988346832756648264705250541823921 : Int) = (2445734188167801368887717971308960767392742820658528766958839827042292184622829636073843198524137485987568272615908890933585841 : Int) * 2261965498805740684840762922797311458614055436036855945575370495019577802097439351260905930486476005673719449259075729320649 * 4687024193737330517909929 := rfl
  have hBridge15 : (q11EdgeS003G036082P01LogP5 * (q11EdgeS003G036082P01LogY ^ 2)) = N3.frac (2445734188167801368887717971308960767392742820658528766958839827042292184622829636073843198524137485987568272615908890933585841) (10601887018301635389861871837812772646037239388115868272912597089358339250337246907814989202413358560974172610165050988346832756648264705250541823921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10601887018301635389861871837812772646037239388115868272912597089358339250337246907814989202413358560974172610165050988346832756648264705250541823921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10601887018301635389861871837812772646037239388115868272912597089358339250337246907814989202413358560974172610165050988346832756648264705250541823921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2445734188167801368887717971308960767392742820658528766958839827042292184622829636073843198524137485987568272615908890933585841 : Int) * 10601887018301635389861871837812772646037239388115868272912597089358339250337246907814989202413358560974172610165050988346832756648264705250541823921 = (2445734188167801368887717971308960767392742820658528766958839827042292184622829636073843198524137485987568272615908890933585841 : Int) * 10601887018301635389861871837812772646037239388115868272912597089358339250337246907814989202413358560974172610165050988346832756648264705250541823921 := rfl
  have hBridge19 : (q11EdgeS003G036082P01LogP5 * (q11EdgeS003G036082P01LogY ^ 2)) = q11EdgeS003G036082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P01LogY ^ 2) 5 q11EdgeS003G036082P01LogP5 q11EdgeS003G036082P01LogP6 q11EdgeS003G036082P01LogP5_exact hBridge19
def q11EdgeS003G036082P01LogPositive : QI := ⟨((744819065427 : Rat) / 549755813888), ((186204766357 : Rat) / 137438953472)⟩
theorem q11EdgeS003G036082P01LogPositive_exact : logPos q11EdgeS003G036082P01LogArgument q11EdgeS003G036082P01LogK = q11EdgeS003G036082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G036082P01LogArgument q11EdgeS003G036082P01LogK q11EdgeS003G036082P01LogDown q11EdgeS003G036082P01LogUp q11EdgeS003G036082P01LogY q11EdgeS003G036082P01LogH0 q11EdgeS003G036082P01LogP6 q11EdgeS003G036082P01LogPositive
    q11EdgeS003G036082P01LogDown_exact q11EdgeS003G036082P01LogUp_exact q11EdgeS003G036082P01LogY_exact q11EdgeS003G036082P01LogH0_exact q11EdgeS003G036082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082P01LogDown = N3.frac (1065441996147) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G036082P01LogUp = N3.frac (266360499037) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G036082P01LogY = N3.frac (-34069631629) (2164953623923) := rfl
  have hBridge7 : q11EdgeS003G036082P01LogH0 = N3.frac (712577959231234345687682018862701170100347826451126136228434567519799999134109803621784536271539209081204255717489371987733732) (712519132123808315724840320681153109463427462351609622856241705931167007660693395647185368103239941787221626516608854736004435) := rfl
  have hBridge8 : q11EdgeS003G036082P01LogP6 = N3.frac (2445734188167801368887717971308960767392742820658528766958839827042292184622829636073843198524137485987568272615908890933585841) (10601887018301635389861871837812772646037239388115868272912597089358339250337246907814989202413358560974172610165050988346832756648264705250541823921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1065441996147 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1065441996146 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G036082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2164953623923 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2164953623922 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-34069631629 : Int) * 1 < (0 : Int) * 2164953623923 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34069631628 rfl
  have hBridge16 : q11EdgeS003G036082P01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G036082P01LogY) = N3.frac (34069631629) (2164953623923) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-34069631629) (2164953623923))
  have hInt18 : (2164953623923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (712519132123808315724840320681153109463427462351609622856241705931167007660693395647185368103239941787221626516608854736004435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1542570877205909656636295998769171868139267190650556900634819771315691696427554069669366396610050044769845021700690771009423483018650098505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-34069631629 : Int) * (712577959231234345687682018862701170100347826451126136228434567519799999134109803621784536271539209081204255717489371987733732 : Int) * (1542570877205909656636295998769171868139267190650556900634819771315691696427554069669366396610050044769845021700690771009423483018650098505 : Int) = (-24277268577952734188552171065539258393226119411960689833516837110729514134253639978231729190379929970226640540001979996344639755777409428 : Int) * 2164953623923 * 712519132123808315724840320681153109463427462351609622856241705931167007660693395647185368103239941787221626516608854736004435 := rfl
  have hBridge22 : (q11EdgeS003G036082P01LogY * q11EdgeS003G036082P01LogH0) = N3.frac (-24277268577952734188552171065539258393226119411960689833516837110729514134253639978231729190379929970226640540001979996344639755777409428) (1542570877205909656636295998769171868139267190650556900634819771315691696427554069669366396610050044769845021700690771009423483018650098505) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1542570877205909656636295998769171868139267190650556900634819771315691696427554069669366396610050044769845021700690771009423483018650098505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1542570877205909656636295998769171868139267190650556900634819771315691696427554069669366396610050044769845021700690771009423483018650098505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-24277268577952734188552171065539258393226119411960689833516837110729514134253639978231729190379929970226640540001979996344639755777409428 : Int) * (1542570877205909656636295998769171868139267190650556900634819771315691696427554069669366396610050044769845021700690771009423483018650098505 : Int) = (-48554537155905468377104342131078516786452238823921379667033674221459028268507279956463458380759859940453281080003959992689279511554818856 : Int) * 1 * 1542570877205909656636295998769171868139267190650556900634819771315691696427554069669366396610050044769845021700690771009423483018650098505 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G036082P01LogY * q11EdgeS003G036082P01LogH0)) = N3.frac (-48554537155905468377104342131078516786452238823921379667033674221459028268507279956463458380759859940453281080003959992689279511554818856) (1542570877205909656636295998769171868139267190650556900634819771315691696427554069669366396610050044769845021700690771009423483018650098505) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2164953623923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (10601887018301635389861871837812772646037239388115868272912597089358339250337246907814989202413358560974172610165050988346832756648264705250541823921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22952593720694334561998886369676938242014807158512124116463826246843918418758473792980886783383915994006631353583355084383548419324864644681535967357047119262083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34069631629 : Int) * (2445734188167801368887717971308960767392742820658528766958839827042292184622829636073843198524137485987568272615908890933585841 : Int) * (22952593720694334561998886369676938242014807158512124116463826246843918418758473792980886783383915994006631353583355084383548419324864644681535967357047119262083 : Int) = (83325262853328363076846492744939484291883902667770486287387259512544967333885464004659967616024480612546600321511864119133207506920164989 : Int) * 2164953623923 * 10601887018301635389861871837812772646037239388115868272912597089358339250337246907814989202413358560974172610165050988346832756648264705250541823921 := rfl
  have hBridge32 : ((-q11EdgeS003G036082P01LogY) * q11EdgeS003G036082P01LogP6) = N3.frac (83325262853328363076846492744939484291883902667770486287387259512544967333885464004659967616024480612546600321511864119133207506920164989) (22952593720694334561998886369676938242014807158512124116463826246843918418758473792980886783383915994006631353583355084383548419324864644681535967357047119262083) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2164953623923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2164953623923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4687024193737330517909929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-34069631629 : Int) * (-34069631629 : Int) * (4687024193737330517909929 : Int) = (1160739799335757193641 : Int) * 2164953623923 * 2164953623923 := rfl
  have hBridge37 : (q11EdgeS003G036082P01LogY * q11EdgeS003G036082P01LogY) = N3.frac (1160739799335757193641) (4687024193737330517909929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G036082P01LogY ^ 2) = (q11EdgeS003G036082P01LogY * q11EdgeS003G036082P01LogY) := pow_two q11EdgeS003G036082P01LogY
  have hBridge39 : (q11EdgeS003G036082P01LogY ^ 2) = N3.frac (1160739799335757193641) (4687024193737330517909929) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4687024193737330517909929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4687024193737330517909929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4687024193737330517909929 - (1160739799335757193641 : Int) * 1) * (4687024193737330517909929 : Int) = (4685863453937994760716288 : Int) * 1 * 4687024193737330517909929 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G036082P01LogY ^ 2)) = N3.frac (4685863453937994760716288) (4687024193737330517909929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (22952593720694334561998886369676938242014807158512124116463826246843918418758473792980886783383915994006631353583355084383548419324864644681535967357047119262083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4687024193737330517909929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (22946909519391257830172920766263196599291035216164584218849324593600079892018657709923271118598657331059271131708439211310750476724451246529111556319481509707776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4685863453937994760716288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (83325262853328363076846492744939484291883902667770486287387259512544967333885464004659967616024480612546600321511864119133207506920164989 : Int) * 4687024193737330517909929 * (22946909519391257830172920766263196599291035216164584218849324593600079892018657709923271118598657331059271131708439211310750476724451246529111556319481509707776 : Int) = (83325262853328363076846492744939484291883902667770486287387259512544967333885464004659967616024480612546600321511864119133207506920164989 : Int) * 22952593720694334561998886369676938242014807158512124116463826246843918418758473792980886783383915994006631353583355084383548419324864644681535967357047119262083 * (4685863453937994760716288 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G036082P01LogY) * q11EdgeS003G036082P01LogP6) / ((1 : Rat) - (q11EdgeS003G036082P01LogY ^ 2))) = N3.frac (83325262853328363076846492744939484291883902667770486287387259512544967333885464004659967616024480612546600321511864119133207506920164989) (22946909519391257830172920766263196599291035216164584218849324593600079892018657709923271118598657331059271131708439211310750476724451246529111556319481509707776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (22946909519391257830172920766263196599291035216164584218849324593600079892018657709923271118598657331059271131708439211310750476724451246529111556319481509707776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (11473454759695628915086460383131598299645517608082292109424662296800039946009328854961635559299328665529635565854219605655375238362225623264555778159740754853888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (83325262853328363076846492744939484291883902667770486287387259512544967333885464004659967616024480612546600321511864119133207506920164989 : Int) * (11473454759695628915086460383131598299645517608082292109424662296800039946009328854961635559299328665529635565854219605655375238362225623264555778159740754853888 : Int) = (83325262853328363076846492744939484291883902667770486287387259512544967333885464004659967616024480612546600321511864119133207506920164989 : Int) * 1 * 22946909519391257830172920766263196599291035216164584218849324593600079892018657709923271118598657331059271131708439211310750476724451246529111556319481509707776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G036082P01LogY) * q11EdgeS003G036082P01LogP6) / ((1 : Rat) - (q11EdgeS003G036082P01LogY ^ 2)))) = N3.frac (83325262853328363076846492744939484291883902667770486287387259512544967333885464004659967616024480612546600321511864119133207506920164989) (11473454759695628915086460383131598299645517608082292109424662296800039946009328854961635559299328665529635565854219605655375238362225623264555778159740754853888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G036082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G036082P01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G036082P01LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G036082P01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((266360499037 : Int) * 1099511627776 - (1065441996147 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G036082P01LogUp - q11EdgeS003G036082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1065441996147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1065441996147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1065441996147 : Int) = (1 : Int) * 1099511627776 * (1065441996147 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G036082P01LogUp - q11EdgeS003G036082P01LogDown) / q11EdgeS003G036082P01LogDown) = N3.frac (1) (1065441996147) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1542570877205909656636295998769171868139267190650556900634819771315691696427554069669366396610050044769845021700690771009423483018650098505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (11473454759695628915086460383131598299645517608082292109424662296800039946009328854961635559299328665529635565854219605655375238362225623264555778159740754853888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1204712749768041036084078340228817821462779348848640671489589541164004194330979529770971733726429509880611734414693058593814400028033690442778356706772779259658240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-48554537155905468377104342131078516786452238823921379667033674221459028268507279956463458380759859940453281080003959992689279511554818856 : Int) * 11473454759695628915086460383131598299645517608082292109424662296800039946009328854961635559299328665529635565854219605655375238362225623264555778159740754853888 - (83325262853328363076846492744939484291883902667770486287387259512544967333885464004659967616024480612546600321511864119133207506920164989 : Int) * 1542570877205909656636295998769171868139267190650556900634819771315691696427554069669366396610050044769845021700690771009423483018650098505) * (1204712749768041036084078340228817821462779348848640671489589541164004194330979529770971733726429509880611734414693058593814400028033690442778356706772779259658240 : Int) = (-37919988530288649808736103063104224529486693606020069106872567972613485444811508749536100024536304757462975494240304813780166909487504723836320311863188725444933 : Int) * 1542570877205909656636295998769171868139267190650556900634819771315691696427554069669366396610050044769845021700690771009423483018650098505 * 11473454759695628915086460383131598299645517608082292109424662296800039946009328854961635559299328665529635565854219605655375238362225623264555778159740754853888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G036082P01LogY * q11EdgeS003G036082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G036082P01LogY) * q11EdgeS003G036082P01LogP6) / ((1 : Rat) - (q11EdgeS003G036082P01LogY ^ 2))))) = N3.frac (-37919988530288649808736103063104224529486693606020069106872567972613485444811508749536100024536304757462975494240304813780166909487504723836320311863188725444933) (1204712749768041036084078340228817821462779348848640671489589541164004194330979529770971733726429509880611734414693058593814400028033690442778356706772779259658240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G036082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1204712749768041036084078340228817821462779348848640671489589541164004194330979529770971733726429509880611734414693058593814400028033690442778356706772779259658240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (114890360810093024834068140051728994509008345494140689038237527958298129494760468461129353878634406078396962586850458011037292483142251056936107321431425024000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-37919988530288649808736103063104224529486693606020069106872567972613485444811508749536100024536304757462975494240304813780166909487504723836320311863188725444933 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1204712749768041036084078340228817821462779348848640671489589541164004194330979529770971733726429509880611734414693058593814400028033690442778356706772779259658240) * (114890360810093024834068140051728994509008345494140689038237527958298129494760468461129353878634406078396962586850458011037292483142251056936107321431425024000000000000000000000 : Int) = (155655527424086041795551247754132466061137929426719921066804693093510732270753875782213818204158265008926997943510453811466878023810431720629529462715905601729738491406550098891 : Int) * 1204712749768041036084078340228817821462779348848640671489589541164004194330979529770971733726429509880611734414693058593814400028033690442778356706772779259658240 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G036082P01LogY * q11EdgeS003G036082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G036082P01LogY) * q11EdgeS003G036082P01LogP6) / ((1 : Rat) - (q11EdgeS003G036082P01LogY ^ 2))))) + ((q11EdgeS003G036082P01LogK : Rat) * L2.lo)) = N3.frac (155655527424086041795551247754132466061137929426719921066804693093510732270753875782213818204158265008926997943510453811466878023810431720629529462715905601729738491406550098891) (114890360810093024834068140051728994509008345494140689038237527958298129494760468461129353878634406078396962586850458011037292483142251056936107321431425024000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1542570877205909656636295998769171868139267190650556900634819771315691696427554069669366396610050044769845021700690771009423483018650098505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (11473454759695628915086460383131598299645517608082292109424662296800039946009328854961635559299328665529635565854219605655375238362225623264555778159740754853888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1204712749768041036084078340228817821462779348848640671489589541164004194330979529770971733726429509880611734414693058593814400028033690442778356706772779259658240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-48554537155905468377104342131078516786452238823921379667033674221459028268507279956463458380759859940453281080003959992689279511554818856 : Int) * 11473454759695628915086460383131598299645517608082292109424662296800039946009328854961635559299328665529635565854219605655375238362225623264555778159740754853888 + (83325262853328363076846492744939484291883902667770486287387259512544967333885464004659967616024480612546600321511864119133207506920164989 : Int) * 1542570877205909656636295998769171868139267190650556900634819771315691696427554069669366396610050044769845021700690771009423483018650098505) * (1204712749768041036084078340228817821462779348848640671489589541164004194330979529770971733726429509880611734414693058593814400028033690442778356706772779259658240 : Int) = (-37919988530288649808718604757905025573240555842543631815171272353053253642691157425038465581396188810021996901040939672851532123419987232371302338286735490797243 : Int) * 1542570877205909656636295998769171868139267190650556900634819771315691696427554069669366396610050044769845021700690771009423483018650098505 * 11473454759695628915086460383131598299645517608082292109424662296800039946009328854961635559299328665529635565854219605655375238362225623264555778159740754853888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G036082P01LogY * q11EdgeS003G036082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G036082P01LogY) * q11EdgeS003G036082P01LogP6) / ((1 : Rat) - (q11EdgeS003G036082P01LogY ^ 2))))) = N3.frac (-37919988530288649808718604757905025573240555842543631815171272353053253642691157425038465581396188810021996901040939672851532123419987232371302338286735490797243) (1204712749768041036084078340228817821462779348848640671489589541164004194330979529770971733726429509880611734414693058593814400028033690442778356706772779259658240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1204712749768041036084078340228817821462779348848640671489589541164004194330979529770971733726429509880611734414693058593814400028033690442778356706772779259658240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1065441996147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1204712749768041036084078340228817821462779348848640671489589541164004194330979529770971733726429509880611734414693058593814400028033690442778356706772779259658240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-37919988530288649808718604757905025573240555842543631815171272353053253642691157425038465581396188810021996901040939672851532123419987232371302338286735490797243 : Int) * 1065441996147 + (1 : Int) * 1204712749768041036084078340228817821462779348848640671489589541164004194330979529770971733726429509880611734414693058593814400028033690442778356706772779259658240) * (1204712749768041036084078340228817821462779348848640671489589541164004194330979529770971733726429509880611734414693058593814400028033690442778356706772779259658240 : Int) = (-37919988529157933397947590130375044870300523940393423481133949455574653526355354591498181035262576572115815745677130356125281087755859442738532028971125294747323 : Int) * 1204712749768041036084078340228817821462779348848640671489589541164004194330979529770971733726429509880611734414693058593814400028033690442778356706772779259658240 * 1065441996147 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G036082P01LogY * q11EdgeS003G036082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G036082P01LogY) * q11EdgeS003G036082P01LogP6) / ((1 : Rat) - (q11EdgeS003G036082P01LogY ^ 2))))) + ((q11EdgeS003G036082P01LogUp - q11EdgeS003G036082P01LogDown) / q11EdgeS003G036082P01LogDown)) = N3.frac (-37919988529157933397947590130375044870300523940393423481133949455574653526355354591498181035262576572115815745677130356125281087755859442738532028971125294747323) (1204712749768041036084078340228817821462779348848640671489589541164004194330979529770971733726429509880611734414693058593814400028033690442778356706772779259658240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G036082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1204712749768041036084078340228817821462779348848640671489589541164004194330979529770971733726429509880611734414693058593814400028033690442778356706772779259658240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (114890360810093024834068140051728994509008345494140689038237527958298129494760468461129353878634406078396962586850458011037292483142251056936107321431425024000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-37919988529157933397947590130375044870300523940393423481133949455574653526355354591498181035262576572115815745677130356125281087755859442738532028971125294747323 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1204712749768041036084078340228817821462779348848640671489589541164004194330979529770971733726429509880611734414693058593814400028033690442778356706772779259658240) * (114890360810093024834068140051728994509008345494140689038237527958298129494760468461129353878634406078396962586850458011037292483142251056936107321431425024000000000000000000000 : Int) = (155655527424193875315791834839118700891169736977730461196338859163946839263612317444083432555233979811181589238372822726778320331336164848060008234206778062246016444879979355189 : Int) * 1204712749768041036084078340228817821462779348848640671489589541164004194330979529770971733726429509880611734414693058593814400028033690442778356706772779259658240 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G036082P01LogY * q11EdgeS003G036082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G036082P01LogY) * q11EdgeS003G036082P01LogP6) / ((1 : Rat) - (q11EdgeS003G036082P01LogY ^ 2))))) + ((q11EdgeS003G036082P01LogUp - q11EdgeS003G036082P01LogDown) / q11EdgeS003G036082P01LogDown)) + ((q11EdgeS003G036082P01LogK : Rat) * L2.hi)) = N3.frac (155655527424193875315791834839118700891169736977730461196338859163946839263612317444083432555233979811181589238372822726778320331336164848060008234206778062246016444879979355189) (114890360810093024834068140051728994509008345494140689038237527958298129494760468461129353878634406078396962586850458011037292483142251056936107321431425024000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (114890360810093024834068140051728994509008345494140689038237527958298129494760468461129353878634406078396962586850458011037292483142251056936107321431425024000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1489638130854 : Int) * 114890360810093024834068140051728994509008345494140689038237527958298129494760468461129353878634406078396962586850458011037292483142251056936107321431425024000000000000000000000 ≤ (155655527424086041795551247754132466061137929426719921066804693093510732270753875782213818204158265008926997943510453811466878023810431720629529462715905601729738491406550098891 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 100025312023054565844177738254818671848241892780864460045297742082895095076672056852523215251639143515298655543007593991722698150369576603863521514819439417218487020137182396416 rfl
  have hInt115 : (155655527424086041795551247754132466061137929426719921066804693093510732270753875782213818204158265008926997943510453811466878023810431720629529462715905601729738491406550098891 : Int) * 1099511627776 < ((1489638130854 : Int)+1) * 114890360810093024834068140051728994509008345494140689038237527958298129494760468461129353878634406078396962586850458011037292483142251056936107321431425024000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14865048787038458989890401796910322660766452713276228992939785875403034418088411608606138626995262563098307043842864019314594332772674453072585806611985606781512979862817603583 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G036082P01LogY * q11EdgeS003G036082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G036082P01LogY) * q11EdgeS003G036082P01LogP6) / ((1 : Rat) - (q11EdgeS003G036082P01LogY ^ 2))))) + ((q11EdgeS003G036082P01LogK : Rat) * L2.lo))) = N3.frac (1489638130854) 1099511627776 := root129_rdn_cert (1489638130854 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (114890360810093024834068140051728994509008345494140689038237527958298129494760468461129353878634406078396962586850458011037292483142251056936107321431425024000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1489638130856 : Int)-1) * 114890360810093024834068140051728994509008345494140689038237527958298129494760468461129353878634406078396962586850458011037292483142251056936107321431425024000000000000000000000 < (155655527424193875315791834839118700891169736977730461196338859163946839263612317444083432555233979811181589238372822726778320331336164848060008234206778062246016444879979355189 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 103699160581505689965207506724749087606400678843804599718973684046878564366905855016022980222688366820624524917664557526617811616080275863869335582051076361650681777132262129663 rfl
  have hInt119 : (155655527424193875315791834839118700891169736977730461196338859163946839263612317444083432555233979811181589238372822726778320331336164848060008234206778062246016444879979355189 : Int) * 1099511627776 ≤ (1489638130856 : Int) * 114890360810093024834068140051728994509008345494140689038237527958298129494760468461129353878634406078396962586850458011037292483142251056936107321431425024000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11191200228587334868860633326979906902607666650336089319263843911419565127854613445106373655946039257772437669185900484419480867061975193066771739380348662349318222867737870336 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G036082P01LogY * q11EdgeS003G036082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G036082P01LogY) * q11EdgeS003G036082P01LogP6) / ((1 : Rat) - (q11EdgeS003G036082P01LogY ^ 2))))) + ((q11EdgeS003G036082P01LogUp - q11EdgeS003G036082P01LogDown) / q11EdgeS003G036082P01LogDown)) + ((q11EdgeS003G036082P01LogK : Rat) * L2.hi))) = N3.frac (1489638130856) 1099511627776 := root129_rup_cert (1489638130856 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G036082P01LogPositive.lo = N3.frac (744819065427) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G036082P01LogPositive.hi = N3.frac (186204766357) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1489638130854 : Int) * 549755813888 = (744819065427 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G036082P01LogY * q11EdgeS003G036082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G036082P01LogY) * q11EdgeS003G036082P01LogP6) / ((1 : Rat) - (q11EdgeS003G036082P01LogY ^ 2))))) + ((q11EdgeS003G036082P01LogK : Rat) * L2.lo))) = q11EdgeS003G036082P01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1489638130856 : Int) * 137438953472 = (186204766357 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G036082P01LogY * q11EdgeS003G036082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G036082P01LogY) * q11EdgeS003G036082P01LogP6) / ((1 : Rat) - (q11EdgeS003G036082P01LogY ^ 2))))) + ((q11EdgeS003G036082P01LogUp - q11EdgeS003G036082P01LogDown) / q11EdgeS003G036082P01LogDown)) + ((q11EdgeS003G036082P01LogK : Rat) * L2.hi))) = q11EdgeS003G036082P01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G036082P01LogValue : QI := ⟨((744819065427 : Rat) / 549755813888), ((186204766357 : Rat) / 137438953472)⟩
theorem q11EdgeS003G036082P01LogValue_exact : logI q11EdgeS003G036082P01LogArgument = q11EdgeS003G036082P01LogValue := by
  refine q11LogI082_exact q11EdgeS003G036082P01LogArgument q11EdgeS003G036082P01LogK q11EdgeS003G036082P01LogPositive q11EdgeS003G036082P01LogValue q11EdgeS003G036082P01LogK_exact q11EdgeS003G036082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082P01LogArgument = N3.frac (6544047233438686858515647082837401656769) (1688326547080614763438832255820006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1688326547080614763438832255820006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1688326547080614763438832255820006249999 rfl
  have hInt7 : (0 : Int) * 1688326547080614763438832255820006250000 < (6544047233438686858515647082837401656769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6544047233438686858515647082837401656768 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G036082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G036082P01LogPositive.lo = N3.frac (744819065427) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G036082P01LogPositive.hi = N3.frac (186204766357) (137438953472) := rfl
  have hBridge11 : q11EdgeS003G036082P01LogValue.lo = N3.frac (744819065427) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G036082P01LogValue.hi = N3.frac (186204766357) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (744819065427 : Int) * 549755813888 = (744819065427 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G036082P01LogPositive.lo = q11EdgeS003G036082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (186204766357 : Int) * 137438953472 = (186204766357 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS003G036082P01LogPositive.hi = q11EdgeS003G036082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G036082P01AtanMagnitude : Rat := ((11183873268431500841 : Rat) / 2910835459375000000)
def q11EdgeS003G036082P01AtanReduced : Rat := ((2910835459375000000 : Rat) / 11183873268431500841)
def q11EdgeS003G036082P01AtanRatio : Rat := ((459468569068499159 : Rat) / 47646328533101003364)
def q11EdgeS003G036082P01AtanDown : Rat := ((10602937305 : Rat) / 1099511627776)
def q11EdgeS003G036082P01AtanUp : Rat := ((5301468653 : Rat) / 549755813888)
def q11EdgeS003G036082P01AtanIndex : Nat := 1
theorem q11EdgeS003G036082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G036082P01AtanArgument = q11EdgeS003G036082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G036082P01AtanArgument = N3.frac (11183873268431500841) (2910835459375000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2910835459375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2910835459374999999 rfl
  have hInt5 : (0 : Int) * 2910835459375000000 ≤ (11183873268431500841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11183873268431500841 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G036082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G036082P01AtanMagnitude = N3.frac (11183873268431500841) (2910835459375000000) := rfl
  have hInt8 : (2910835459375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2910835459375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11183873268431500841 : Int) * 2910835459375000000 = (11183873268431500841 : Int) * 2910835459375000000 := rfl
  have hBridge11 : q11EdgeS003G036082P01AtanArgument = q11EdgeS003G036082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G036082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G036082P01AtanMagnitude = q11EdgeS003G036082P01AtanReduced := by
  have hBridge1 : q11EdgeS003G036082P01AtanMagnitude = N3.frac (11183873268431500841) (2910835459375000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2910835459375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2910835459374999999 rfl
  have hInt5 : (1 : Int) * 2910835459375000000 < (11183873268431500841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8273037809056500840 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G036082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2910835459375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11183873268431500841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11183873268431500841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2910835459375000000 * (11183873268431500841 : Int) = (2910835459375000000 : Int) * 1 * (11183873268431500841 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G036082P01AtanMagnitude) = N3.frac (2910835459375000000) (11183873268431500841) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G036082P01AtanReduced = N3.frac (2910835459375000000) (11183873268431500841) := rfl
  have hInt14 : (11183873268431500841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11183873268431500841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2910835459375000000 : Int) * 11183873268431500841 = (2910835459375000000 : Int) * 11183873268431500841 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G036082P01AtanMagnitude) = q11EdgeS003G036082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G036082P01AtanIndex_exact : atIdx q11EdgeS003G036082P01AtanReduced = q11EdgeS003G036082P01AtanIndex := by
  have hBridge1 : q11EdgeS003G036082P01AtanReduced = N3.frac (2910835459375000000) (11183873268431500841) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (11183873268431500841 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11183873268431500840 rfl
  have hInt12 : (1 : Int) * 11183873268431500841 ≤ (2910835459375000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12102810406568499159 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G036082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (11183873268431500841 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11183873268431500840 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (2910835459375000000 : Int) * 8 < (3 : Int) * 11183873268431500841 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10264936130294502522 rfl
  have hBridge25 : q11EdgeS003G036082P01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G036082P01AtanIndex]
theorem q11EdgeS003G036082P01AtanRatio_exact : (q11EdgeS003G036082P01AtanReduced - (q11EdgeS003G036082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G036082P01AtanReduced * ((q11EdgeS003G036082P01AtanIndex : Rat) / 4)) = q11EdgeS003G036082P01AtanRatio := by
  have hBridge1 : q11EdgeS003G036082P01AtanReduced = N3.frac (2910835459375000000) (11183873268431500841) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G036082P01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G036082P01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G036082P01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G036082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (11183873268431500841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (44735493073726003364 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2910835459375000000 : Int) * 4 - (1 : Int) * 11183873268431500841) * (44735493073726003364 : Int) = (459468569068499159 : Int) * 11183873268431500841 * 4 := rfl
  have hBridge16 : (q11EdgeS003G036082P01AtanReduced - ((q11EdgeS003G036082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (459468569068499159) (44735493073726003364) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (11183873268431500841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11183873268431500841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2910835459375000000 : Int) * (1 : Int) * (11183873268431500841 : Int) = (727708864843750000 : Int) * 11183873268431500841 * 4 := rfl
  have hBridge22 : (q11EdgeS003G036082P01AtanReduced * ((q11EdgeS003G036082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (727708864843750000) (11183873268431500841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11183873268431500841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11183873268431500841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 11183873268431500841 + (727708864843750000 : Int) * 1) * (11183873268431500841 : Int) = (11911582133275250841 : Int) * 1 * 11183873268431500841 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G036082P01AtanReduced * ((q11EdgeS003G036082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (11911582133275250841) (11183873268431500841) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (44735493073726003364 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11183873268431500841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (47646328533101003364 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11911582133275250841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (459468569068499159 : Int) * 11183873268431500841 * (47646328533101003364 : Int) = (459468569068499159 : Int) * 44735493073726003364 * (11911582133275250841 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G036082P01AtanReduced - ((q11EdgeS003G036082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G036082P01AtanReduced * ((q11EdgeS003G036082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (459468569068499159) (47646328533101003364) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G036082P01AtanRatio = N3.frac (459468569068499159) (47646328533101003364) := rfl
  have hInt35 : (47646328533101003364 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (47646328533101003364 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (459468569068499159 : Int) * 47646328533101003364 = (459468569068499159 : Int) * 47646328533101003364 := rfl
  have hBridge38 : ((q11EdgeS003G036082P01AtanReduced - ((q11EdgeS003G036082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G036082P01AtanReduced * ((q11EdgeS003G036082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G036082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G036082P01AtanDown_exact : rdn q11EdgeS003G036082P01AtanRatio = q11EdgeS003G036082P01AtanDown := by
  have hBridge1 : q11EdgeS003G036082P01AtanRatio = N3.frac (459468569068499159) (47646328533101003364) := rfl
  have hInt2 : 0 < (47646328533101003364 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (10602937305 : Int) * 47646328533101003364 ≤ (459468569068499159 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38512438456290946364 rfl
  have hInt4 : (459468569068499159 : Int) * 1099511627776 < ((10602937305 : Int)+1) * 47646328533101003364 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9133890076810056999 rfl
  have hBridge5 : (rdn q11EdgeS003G036082P01AtanRatio) = N3.frac (10602937305) 1099511627776 := root129_rdn_cert (10602937305 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G036082P01AtanDown = N3.frac (10602937305) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10602937305 : Int) * 1099511627776 = (10602937305 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G036082P01AtanRatio) = q11EdgeS003G036082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G036082P01AtanUp_exact : rup q11EdgeS003G036082P01AtanRatio = q11EdgeS003G036082P01AtanUp := by
  have hBridge1 : q11EdgeS003G036082P01AtanRatio = N3.frac (459468569068499159) (47646328533101003364) := rfl
  have hInt2 : 0 < (47646328533101003364 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((10602937306 : Int)-1) * 47646328533101003364 < (459468569068499159 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38512438456290946363 rfl
  have hInt4 : (459468569068499159 : Int) * 1099511627776 ≤ (10602937306 : Int) * 47646328533101003364 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9133890076810057000 rfl
  have hBridge5 : (rup q11EdgeS003G036082P01AtanRatio) = N3.frac (10602937306) 1099511627776 := root129_rup_cert (10602937306 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G036082P01AtanUp = N3.frac (5301468653) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10602937306 : Int) * 549755813888 = (5301468653 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G036082P01AtanRatio) = q11EdgeS003G036082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G036082P01AtanH0 : Rat := ((198827077554919957033635989222760509170825819945448157709171777097819737454103613416314691736191916176968129239939305447977 : Rat) / (77 * 2 ^ 400))
def q11EdgeS003G036082P01AtanH1 : Rat := ((164461825532004466769230550334054351295885004020563298024157139386934345718037489171684900471312597 : Rat) / (231 * 2 ^ 320))
def q11EdgeS003G036082P01AtanH2 : Rat := ((136038187847496427422857481341757110065518634556563775814985498993936768877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G036082P01AtanH3 : Rat := ((16075355311875619548070907948192264198023826319911 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G036082P01AtanH4 : Rat := ((13297172215245477075800711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G036082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G036082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G036082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G036082P01AtanP1 : Rat := ((112422279493760663025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G036082P01AtanP2 : Rat := ((12638768926573239279442660300887602150625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G036082P01AtanP3 : Rat := ((1420879212720274145211831888688191159254672208270015918140625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G036082P01AtanP4 : Rat := ((159738479979313271060693654490760012944581455333208151268090452952794125187890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G036082P01AtanP5 : Rat := ((17958164042142848572779336961799468955067280637370086713379747769562231547078163544332102701181640625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G036082P01AtanP6 : Rat := ((2018897737140586064263917378412132626196407175932642135737369644599480300154535299472418051677699042549324700957275390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G036082P01AtanH6_exact : hsum (-q11EdgeS003G036082P01AtanDown ^ 2) 6 0 = q11EdgeS003G036082P01AtanH6 := by
  have hBridge1 : q11EdgeS003G036082P01AtanDown = N3.frac (10602937305) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10602937305 : Int) * (10602937305 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (112422279493760663025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G036082P01AtanDown * q11EdgeS003G036082P01AtanDown) = N3.frac (112422279493760663025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P01AtanDown ^ 2) = (q11EdgeS003G036082P01AtanDown * q11EdgeS003G036082P01AtanDown) := pow_two q11EdgeS003G036082P01AtanDown
  have hBridge8 : (q11EdgeS003G036082P01AtanDown ^ 2) = N3.frac (112422279493760663025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082P01AtanDown ^ 2)) = N3.frac (-112422279493760663025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (112422279493760663025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G036082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G036082P01AtanH5_exact : hsum (-q11EdgeS003G036082P01AtanDown ^ 2) 5 1 = q11EdgeS003G036082P01AtanH5 := by
  have hBridge1 : q11EdgeS003G036082P01AtanDown = N3.frac (10602937305) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10602937305 : Int) * (10602937305 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (112422279493760663025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G036082P01AtanDown * q11EdgeS003G036082P01AtanDown) = N3.frac (112422279493760663025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P01AtanDown ^ 2) = (q11EdgeS003G036082P01AtanDown * q11EdgeS003G036082P01AtanDown) := pow_two q11EdgeS003G036082P01AtanDown
  have hBridge8 : (q11EdgeS003G036082P01AtanDown ^ 2) = N3.frac (112422279493760663025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082P01AtanDown ^ 2)) = N3.frac (-112422279493760663025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (112422279493760663025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-112422279493760663025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G036082P01AtanDown ^ 2)) * q11EdgeS003G036082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G036082P01AtanDown ^ 2)) * q11EdgeS003G036082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G036082P01AtanDown ^ 2)) * q11EdgeS003G036082P01AtanH6)) = q11EdgeS003G036082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082P01AtanDown ^ 2) 5 0 q11EdgeS003G036082P01AtanH6 q11EdgeS003G036082P01AtanH5 q11EdgeS003G036082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_cf00b24f76c8b302 : q11EdgeS003G036082P01AtanH4 = N3.frac (13297172215245477075800711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G036082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P01AtanH4_exact : hsum (-q11EdgeS003G036082P01AtanDown ^ 2) 4 2 = q11EdgeS003G036082P01AtanH4 := by
  have hBridge1 : q11EdgeS003G036082P01AtanDown = N3.frac (10602937305) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10602937305 : Int) * (10602937305 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (112422279493760663025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G036082P01AtanDown * q11EdgeS003G036082P01AtanDown) = N3.frac (112422279493760663025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P01AtanDown ^ 2) = (q11EdgeS003G036082P01AtanDown * q11EdgeS003G036082P01AtanDown) := pow_two q11EdgeS003G036082P01AtanDown
  have hBridge8 : (q11EdgeS003G036082P01AtanDown ^ 2) = N3.frac (112422279493760663025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082P01AtanDown ^ 2)) = N3.frac (-112422279493760663025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (112422279493760663025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082P01AtanH4 = N3.frac (13297172215245477075800711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cf00b24f76c8b302
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-112422279493760663025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-112422279493760663025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G036082P01AtanDown ^ 2)) * q11EdgeS003G036082P01AtanH5) = N3.frac (-112422279493760663025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-112422279493760663025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297172215245477075800711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G036082P01AtanDown ^ 2)) * q11EdgeS003G036082P01AtanH5)) = N3.frac (13297172215245477075800711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297172215245477075800711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297172215245477075800711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G036082P01AtanDown ^ 2)) * q11EdgeS003G036082P01AtanH5)) = q11EdgeS003G036082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082P01AtanDown ^ 2) 4 1 q11EdgeS003G036082P01AtanH5 q11EdgeS003G036082P01AtanH4 q11EdgeS003G036082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_eb9db0018cd3f529 : q11EdgeS003G036082P01AtanH3 = N3.frac (16075355311875619548070907948192264198023826319911) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G036082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P01AtanH3_exact : hsum (-q11EdgeS003G036082P01AtanDown ^ 2) 3 3 = q11EdgeS003G036082P01AtanH3 := by
  have hBridge1 : q11EdgeS003G036082P01AtanDown = N3.frac (10602937305) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10602937305 : Int) * (10602937305 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (112422279493760663025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G036082P01AtanDown * q11EdgeS003G036082P01AtanDown) = N3.frac (112422279493760663025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P01AtanDown ^ 2) = (q11EdgeS003G036082P01AtanDown * q11EdgeS003G036082P01AtanDown) := pow_two q11EdgeS003G036082P01AtanDown
  have hBridge8 : (q11EdgeS003G036082P01AtanDown ^ 2) = N3.frac (112422279493760663025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082P01AtanDown ^ 2)) = N3.frac (-112422279493760663025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (112422279493760663025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082P01AtanH3 = N3.frac (16075355311875619548070907948192264198023826319911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_eb9db0018cd3f529
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082P01AtanH4 = N3.frac (13297172215245477075800711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cf00b24f76c8b302
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-112422279493760663025 : Int) * (13297172215245477075800711 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-166099823473221738517887383835574027347378975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G036082P01AtanDown ^ 2)) * q11EdgeS003G036082P01AtanH4) = N3.frac (-166099823473221738517887383835574027347378975) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-166099823473221738517887383835574027347378975 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16075355311875619548070907948192264198023826319911 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G036082P01AtanDown ^ 2)) * q11EdgeS003G036082P01AtanH4)) = N3.frac (16075355311875619548070907948192264198023826319911) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16075355311875619548070907948192264198023826319911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16075355311875619548070907948192264198023826319911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G036082P01AtanDown ^ 2)) * q11EdgeS003G036082P01AtanH4)) = q11EdgeS003G036082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082P01AtanDown ^ 2) 3 2 q11EdgeS003G036082P01AtanH4 q11EdgeS003G036082P01AtanH3 q11EdgeS003G036082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e0edcebfc0676247 : q11EdgeS003G036082P01AtanH2 = N3.frac (136038187847496427422857481341757110065518634556563775814985498993936768877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G036082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P01AtanH2_exact : hsum (-q11EdgeS003G036082P01AtanDown ^ 2) 2 4 = q11EdgeS003G036082P01AtanH2 := by
  have hBridge1 : q11EdgeS003G036082P01AtanDown = N3.frac (10602937305) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10602937305 : Int) * (10602937305 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (112422279493760663025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G036082P01AtanDown * q11EdgeS003G036082P01AtanDown) = N3.frac (112422279493760663025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P01AtanDown ^ 2) = (q11EdgeS003G036082P01AtanDown * q11EdgeS003G036082P01AtanDown) := pow_two q11EdgeS003G036082P01AtanDown
  have hBridge8 : (q11EdgeS003G036082P01AtanDown ^ 2) = N3.frac (112422279493760663025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082P01AtanDown ^ 2)) = N3.frac (-112422279493760663025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (112422279493760663025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082P01AtanH2 = N3.frac (136038187847496427422857481341757110065518634556563775814985498993936768877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e0edcebfc0676247
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082P01AtanH3 = N3.frac (16075355311875619548070907948192264198023826319911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_eb9db0018cd3f529
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-112422279493760663025 : Int) * (16075355311875619548070907948192264198023826319911 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-1807228087833191011285243089523130639525100571776792075635701118990775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G036082P01AtanDown ^ 2)) * q11EdgeS003G036082P01AtanH3) = N3.frac (-1807228087833191011285243089523130639525100571776792075635701118990775) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-1807228087833191011285243089523130639525100571776792075635701118990775 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136038187847496427422857481341757110065518634556563775814985498993936768877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G036082P01AtanDown ^ 2)) * q11EdgeS003G036082P01AtanH3)) = N3.frac (136038187847496427422857481341757110065518634556563775814985498993936768877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136038187847496427422857481341757110065518634556563775814985498993936768877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136038187847496427422857481341757110065518634556563775814985498993936768877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G036082P01AtanDown ^ 2)) * q11EdgeS003G036082P01AtanH3)) = q11EdgeS003G036082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082P01AtanDown ^ 2) 2 3 q11EdgeS003G036082P01AtanH3 q11EdgeS003G036082P01AtanH2 q11EdgeS003G036082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3b38d3ed371e5941 : q11EdgeS003G036082P01AtanH1 = N3.frac (164461825532004466769230550334054351295885004020563298024157139386934345718037489171684900471312597) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G036082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P01AtanH1_exact : hsum (-q11EdgeS003G036082P01AtanDown ^ 2) 1 5 = q11EdgeS003G036082P01AtanH1 := by
  have hBridge1 : q11EdgeS003G036082P01AtanDown = N3.frac (10602937305) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10602937305 : Int) * (10602937305 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (112422279493760663025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G036082P01AtanDown * q11EdgeS003G036082P01AtanDown) = N3.frac (112422279493760663025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P01AtanDown ^ 2) = (q11EdgeS003G036082P01AtanDown * q11EdgeS003G036082P01AtanDown) := pow_two q11EdgeS003G036082P01AtanDown
  have hBridge8 : (q11EdgeS003G036082P01AtanDown ^ 2) = N3.frac (112422279493760663025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082P01AtanDown ^ 2)) = N3.frac (-112422279493760663025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (112422279493760663025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082P01AtanH1 = N3.frac (164461825532004466769230550334054351295885004020563298024157139386934345718037489171684900471312597) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3b38d3ed371e5941
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082P01AtanH2 = N3.frac (136038187847496427422857481341757110065518634556563775814985498993936768877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e0edcebfc0676247
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-112422279493760663025 : Int) * (136038187847496427422857481341757110065518634556563775814985498993936768877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-3058744635203191728707013667053842841081400299655087255021471792191055690611060027726740934585 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G036082P01AtanDown ^ 2)) * q11EdgeS003G036082P01AtanH2) = N3.frac (-3058744635203191728707013667053842841081400299655087255021471792191055690611060027726740934585) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-3058744635203191728707013667053842841081400299655087255021471792191055690611060027726740934585 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (164461825532004466769230550334054351295885004020563298024157139386934345718037489171684900471312597 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G036082P01AtanDown ^ 2)) * q11EdgeS003G036082P01AtanH2)) = N3.frac (164461825532004466769230550334054351295885004020563298024157139386934345718037489171684900471312597) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (164461825532004466769230550334054351295885004020563298024157139386934345718037489171684900471312597 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (164461825532004466769230550334054351295885004020563298024157139386934345718037489171684900471312597 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G036082P01AtanDown ^ 2)) * q11EdgeS003G036082P01AtanH2)) = q11EdgeS003G036082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082P01AtanDown ^ 2) 1 4 q11EdgeS003G036082P01AtanH2 q11EdgeS003G036082P01AtanH1 q11EdgeS003G036082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_73bfd156b8c35ba9 : q11EdgeS003G036082P01AtanH0 = N3.frac (198827077554919957033635989222760509170825819945448157709171777097819737454103613416314691736191916176968129239939305447977) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G036082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P01AtanH0_exact : hsum (-q11EdgeS003G036082P01AtanDown ^ 2) 0 6 = q11EdgeS003G036082P01AtanH0 := by
  have hBridge1 : q11EdgeS003G036082P01AtanDown = N3.frac (10602937305) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10602937305 : Int) * (10602937305 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (112422279493760663025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G036082P01AtanDown * q11EdgeS003G036082P01AtanDown) = N3.frac (112422279493760663025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P01AtanDown ^ 2) = (q11EdgeS003G036082P01AtanDown * q11EdgeS003G036082P01AtanDown) := pow_two q11EdgeS003G036082P01AtanDown
  have hBridge8 : (q11EdgeS003G036082P01AtanDown ^ 2) = N3.frac (112422279493760663025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082P01AtanDown ^ 2)) = N3.frac (-112422279493760663025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (112422279493760663025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082P01AtanH0 = N3.frac (198827077554919957033635989222760509170825819945448157709171777097819737454103613416314691736191916176968129239939305447977) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_73bfd156b8c35ba9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082P01AtanH1 = N3.frac (164461825532004466769230550334054351295885004020563298024157139386934345718037489171684900471312597) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3b38d3ed371e5941
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-112422279493760663025 : Int) * (164461825532004466769230550334054351295885004020563298024157139386934345718037489171684900471312597 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-6163057772004369869787021471405152561526102402052778788993355810129441193158570168000466378696843596415001962251541975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G036082P01AtanDown ^ 2)) * q11EdgeS003G036082P01AtanH1) = N3.frac (-6163057772004369869787021471405152561526102402052778788993355810129441193158570168000466378696843596415001962251541975) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-6163057772004369869787021471405152561526102402052778788993355810129441193158570168000466378696843596415001962251541975 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198827077554919957033635989222760509170825819945448157709171777097819737454103613416314691736191916176968129239939305447977 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G036082P01AtanDown ^ 2)) * q11EdgeS003G036082P01AtanH1)) = N3.frac (198827077554919957033635989222760509170825819945448157709171777097819737454103613416314691736191916176968129239939305447977) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198827077554919957033635989222760509170825819945448157709171777097819737454103613416314691736191916176968129239939305447977 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198827077554919957033635989222760509170825819945448157709171777097819737454103613416314691736191916176968129239939305447977 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G036082P01AtanDown ^ 2)) * q11EdgeS003G036082P01AtanH1)) = q11EdgeS003G036082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082P01AtanDown ^ 2) 0 5 q11EdgeS003G036082P01AtanH1 q11EdgeS003G036082P01AtanH0 q11EdgeS003G036082P01AtanH1_exact hBridge33
theorem q11EdgeS003G036082P01AtanP0_exact : (q11EdgeS003G036082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G036082P01AtanP0 := by
  have hBridge1 : q11EdgeS003G036082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G036082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_90a0af53824e4e75 : q11EdgeS003G036082P01AtanP1 = N3.frac (112422279493760663025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G036082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P01AtanP1_exact : (q11EdgeS003G036082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G036082P01AtanP1 := by
  have hBridge1 : q11EdgeS003G036082P01AtanP1 = N3.frac (112422279493760663025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_90a0af53824e4e75
  have hBridge2 : q11EdgeS003G036082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G036082P01AtanDown = N3.frac (10602937305) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10602937305 : Int) * (10602937305 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (112422279493760663025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G036082P01AtanDown * q11EdgeS003G036082P01AtanDown) = N3.frac (112422279493760663025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P01AtanDown ^ 2) = (q11EdgeS003G036082P01AtanDown * q11EdgeS003G036082P01AtanDown) := pow_two q11EdgeS003G036082P01AtanDown
  have hBridge10 : (q11EdgeS003G036082P01AtanDown ^ 2) = N3.frac (112422279493760663025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (112422279493760663025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (112422279493760663025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082P01AtanP0 * (q11EdgeS003G036082P01AtanDown ^ 2)) = N3.frac (112422279493760663025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (112422279493760663025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (112422279493760663025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082P01AtanP0 * (q11EdgeS003G036082P01AtanDown ^ 2)) = q11EdgeS003G036082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P01AtanDown ^ 2) 0 q11EdgeS003G036082P01AtanP0 q11EdgeS003G036082P01AtanP1 q11EdgeS003G036082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_29885a89a852b6cc : q11EdgeS003G036082P01AtanP2 = N3.frac (12638768926573239279442660300887602150625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G036082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P01AtanP2_exact : (q11EdgeS003G036082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G036082P01AtanP2 := by
  have hBridge1 : q11EdgeS003G036082P01AtanP2 = N3.frac (12638768926573239279442660300887602150625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_29885a89a852b6cc
  have hBridge2 : q11EdgeS003G036082P01AtanP1 = N3.frac (112422279493760663025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_90a0af53824e4e75
  have hBridge3 : q11EdgeS003G036082P01AtanDown = N3.frac (10602937305) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10602937305 : Int) * (10602937305 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (112422279493760663025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G036082P01AtanDown * q11EdgeS003G036082P01AtanDown) = N3.frac (112422279493760663025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P01AtanDown ^ 2) = (q11EdgeS003G036082P01AtanDown * q11EdgeS003G036082P01AtanDown) := pow_two q11EdgeS003G036082P01AtanDown
  have hBridge10 : (q11EdgeS003G036082P01AtanDown ^ 2) = N3.frac (112422279493760663025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (112422279493760663025 : Int) * (112422279493760663025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (12638768926573239279442660300887602150625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082P01AtanP1 * (q11EdgeS003G036082P01AtanDown ^ 2)) = N3.frac (12638768926573239279442660300887602150625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12638768926573239279442660300887602150625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (12638768926573239279442660300887602150625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082P01AtanP1 * (q11EdgeS003G036082P01AtanDown ^ 2)) = q11EdgeS003G036082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P01AtanDown ^ 2) 1 q11EdgeS003G036082P01AtanP1 q11EdgeS003G036082P01AtanP2 q11EdgeS003G036082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_fd3eb364d8d68a00 : q11EdgeS003G036082P01AtanP3 = N3.frac (1420879212720274145211831888688191159254672208270015918140625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G036082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P01AtanP3_exact : (q11EdgeS003G036082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G036082P01AtanP3 := by
  have hBridge1 : q11EdgeS003G036082P01AtanP3 = N3.frac (1420879212720274145211831888688191159254672208270015918140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fd3eb364d8d68a00
  have hBridge2 : q11EdgeS003G036082P01AtanP2 = N3.frac (12638768926573239279442660300887602150625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_29885a89a852b6cc
  have hBridge3 : q11EdgeS003G036082P01AtanDown = N3.frac (10602937305) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10602937305 : Int) * (10602937305 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (112422279493760663025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G036082P01AtanDown * q11EdgeS003G036082P01AtanDown) = N3.frac (112422279493760663025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P01AtanDown ^ 2) = (q11EdgeS003G036082P01AtanDown * q11EdgeS003G036082P01AtanDown) := pow_two q11EdgeS003G036082P01AtanDown
  have hBridge10 : (q11EdgeS003G036082P01AtanDown ^ 2) = N3.frac (112422279493760663025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12638768926573239279442660300887602150625 : Int) * (112422279493760663025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1420879212720274145211831888688191159254672208270015918140625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082P01AtanP2 * (q11EdgeS003G036082P01AtanDown ^ 2)) = N3.frac (1420879212720274145211831888688191159254672208270015918140625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1420879212720274145211831888688191159254672208270015918140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1420879212720274145211831888688191159254672208270015918140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082P01AtanP2 * (q11EdgeS003G036082P01AtanDown ^ 2)) = q11EdgeS003G036082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P01AtanDown ^ 2) 2 q11EdgeS003G036082P01AtanP2 q11EdgeS003G036082P01AtanP3 q11EdgeS003G036082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_53fb97c4fa880005 : q11EdgeS003G036082P01AtanP4 = N3.frac (159738479979313271060693654490760012944581455333208151268090452952794125187890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G036082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P01AtanP4_exact : (q11EdgeS003G036082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G036082P01AtanP4 := by
  have hBridge1 : q11EdgeS003G036082P01AtanP4 = N3.frac (159738479979313271060693654490760012944581455333208151268090452952794125187890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_53fb97c4fa880005
  have hBridge2 : q11EdgeS003G036082P01AtanP3 = N3.frac (1420879212720274145211831888688191159254672208270015918140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fd3eb364d8d68a00
  have hBridge3 : q11EdgeS003G036082P01AtanDown = N3.frac (10602937305) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10602937305 : Int) * (10602937305 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (112422279493760663025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G036082P01AtanDown * q11EdgeS003G036082P01AtanDown) = N3.frac (112422279493760663025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P01AtanDown ^ 2) = (q11EdgeS003G036082P01AtanDown * q11EdgeS003G036082P01AtanDown) := pow_two q11EdgeS003G036082P01AtanDown
  have hBridge10 : (q11EdgeS003G036082P01AtanDown ^ 2) = N3.frac (112422279493760663025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1420879212720274145211831888688191159254672208270015918140625 : Int) * (112422279493760663025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (159738479979313271060693654490760012944581455333208151268090452952794125187890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082P01AtanP3 * (q11EdgeS003G036082P01AtanDown ^ 2)) = N3.frac (159738479979313271060693654490760012944581455333208151268090452952794125187890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (159738479979313271060693654490760012944581455333208151268090452952794125187890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (159738479979313271060693654490760012944581455333208151268090452952794125187890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082P01AtanP3 * (q11EdgeS003G036082P01AtanDown ^ 2)) = q11EdgeS003G036082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P01AtanDown ^ 2) 3 q11EdgeS003G036082P01AtanP3 q11EdgeS003G036082P01AtanP4 q11EdgeS003G036082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d298ccf6cee8d8bb : q11EdgeS003G036082P01AtanP5 = N3.frac (17958164042142848572779336961799468955067280637370086713379747769562231547078163544332102701181640625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G036082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P01AtanP5_exact : (q11EdgeS003G036082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G036082P01AtanP5 := by
  have hBridge1 : q11EdgeS003G036082P01AtanP5 = N3.frac (17958164042142848572779336961799468955067280637370086713379747769562231547078163544332102701181640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d298ccf6cee8d8bb
  have hBridge2 : q11EdgeS003G036082P01AtanP4 = N3.frac (159738479979313271060693654490760012944581455333208151268090452952794125187890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_53fb97c4fa880005
  have hBridge3 : q11EdgeS003G036082P01AtanDown = N3.frac (10602937305) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10602937305 : Int) * (10602937305 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (112422279493760663025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G036082P01AtanDown * q11EdgeS003G036082P01AtanDown) = N3.frac (112422279493760663025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P01AtanDown ^ 2) = (q11EdgeS003G036082P01AtanDown * q11EdgeS003G036082P01AtanDown) := pow_two q11EdgeS003G036082P01AtanDown
  have hBridge10 : (q11EdgeS003G036082P01AtanDown ^ 2) = N3.frac (112422279493760663025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (159738479979313271060693654490760012944581455333208151268090452952794125187890625 : Int) * (112422279493760663025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (17958164042142848572779336961799468955067280637370086713379747769562231547078163544332102701181640625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082P01AtanP4 * (q11EdgeS003G036082P01AtanDown ^ 2)) = N3.frac (17958164042142848572779336961799468955067280637370086713379747769562231547078163544332102701181640625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17958164042142848572779336961799468955067280637370086713379747769562231547078163544332102701181640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (17958164042142848572779336961799468955067280637370086713379747769562231547078163544332102701181640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082P01AtanP4 * (q11EdgeS003G036082P01AtanDown ^ 2)) = q11EdgeS003G036082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P01AtanDown ^ 2) 4 q11EdgeS003G036082P01AtanP4 q11EdgeS003G036082P01AtanP5 q11EdgeS003G036082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d42c39ab958836cb : q11EdgeS003G036082P01AtanP6 = N3.frac (2018897737140586064263917378412132626196407175932642135737369644599480300154535299472418051677699042549324700957275390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G036082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P01AtanP6_exact : (q11EdgeS003G036082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G036082P01AtanP6 := by
  have hBridge1 : q11EdgeS003G036082P01AtanP6 = N3.frac (2018897737140586064263917378412132626196407175932642135737369644599480300154535299472418051677699042549324700957275390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d42c39ab958836cb
  have hBridge2 : q11EdgeS003G036082P01AtanP5 = N3.frac (17958164042142848572779336961799468955067280637370086713379747769562231547078163544332102701181640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d298ccf6cee8d8bb
  have hBridge3 : q11EdgeS003G036082P01AtanDown = N3.frac (10602937305) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10602937305 : Int) * (10602937305 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (112422279493760663025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G036082P01AtanDown * q11EdgeS003G036082P01AtanDown) = N3.frac (112422279493760663025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P01AtanDown ^ 2) = (q11EdgeS003G036082P01AtanDown * q11EdgeS003G036082P01AtanDown) := pow_two q11EdgeS003G036082P01AtanDown
  have hBridge10 : (q11EdgeS003G036082P01AtanDown ^ 2) = N3.frac (112422279493760663025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17958164042142848572779336961799468955067280637370086713379747769562231547078163544332102701181640625 : Int) * (112422279493760663025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2018897737140586064263917378412132626196407175932642135737369644599480300154535299472418051677699042549324700957275390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082P01AtanP5 * (q11EdgeS003G036082P01AtanDown ^ 2)) = N3.frac (2018897737140586064263917378412132626196407175932642135737369644599480300154535299472418051677699042549324700957275390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2018897737140586064263917378412132626196407175932642135737369644599480300154535299472418051677699042549324700957275390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2018897737140586064263917378412132626196407175932642135737369644599480300154535299472418051677699042549324700957275390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082P01AtanP5 * (q11EdgeS003G036082P01AtanDown ^ 2)) = q11EdgeS003G036082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P01AtanDown ^ 2) 5 q11EdgeS003G036082P01AtanP5 q11EdgeS003G036082P01AtanP6 q11EdgeS003G036082P01AtanP5_exact hBridge19
def q11EdgeS003G036082P01AtanSeries : QI := ⟨((33131776876973837308388249657998001330289080997711246605008418405645939001474037667506327565432622135483385304980338364675567091658518412978486249875873958555 : Rat) / (1001 * 2 ^ 520)), ((33131776880098707607254561178172884501944658063206201644401668311103864128609092884657977195129953095302357892290344640817619401765506684664579187571474330981 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS003G036082P01AtanShifted : QI := ⟨((417154845266958431864813238732077502858279467658387238737410165902377804679215357076390863203730821543529092022497325932711113283445223500189920789293843540558865247346458711 : Rat) / (477313995361328125 * 2 ^ 520)), ((417154845268448486141154664617261611352252465211914798804529742662145992126734141189224066689352457299065006819141595058494235306937016470170757680317153597666021334420455337 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G036082P01AtanPositive : QI := ⟨((2156331041227162283855841849590004883862128958558299263183001626968144802782677153545065483055079470643899084958397637653753455299699883019507439206195617973832303080262434903 : Rat) / (477313995361328125 * 2 ^ 520)), ((2156331041228652338140374935471449087385809963328137890128543350448135759865877874306559261366203804473030383161087481932806671250220895067188842281725006227055413807628844969 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G036082P01AtanValue : QI := ⟨((1447149328857 : Rat) / 1099511627776), ((1447149328859 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_ebf99dadc4950a77 : q11EdgeS003G036082P01AtanSeries.lo = N3.frac (33131776876973837308388249657998001330289080997711246605008418405645939001474037667506327565432622135483385304980338364675567091658518412978486249875873958555) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G036082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d2a55087bee9080e : q11EdgeS003G036082P01AtanSeries.hi = N3.frac (33131776880098707607254561178172884501944658063206201644401668311103864128609092884657977195129953095302357892290344640817619401765506684664579187571474330981) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G036082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P01AtanSeries_exact : atser q11EdgeS003G036082P01AtanRatio = q11EdgeS003G036082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G036082P01AtanRatio q11EdgeS003G036082P01AtanDown q11EdgeS003G036082P01AtanUp q11EdgeS003G036082P01AtanH0 q11EdgeS003G036082P01AtanP6 q11EdgeS003G036082P01AtanSeries
    q11EdgeS003G036082P01AtanDown_exact q11EdgeS003G036082P01AtanUp_exact q11EdgeS003G036082P01AtanH0_exact q11EdgeS003G036082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082P01AtanDown = N3.frac (10602937305) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G036082P01AtanUp = N3.frac (5301468653) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G036082P01AtanH0 = N3.frac (198827077554919957033635989222760509170825819945448157709171777097819737454103613416314691736191916176968129239939305447977) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_73bfd156b8c35ba9
  have hBridge7 : q11EdgeS003G036082P01AtanP6 = N3.frac (2018897737140586064263917378412132626196407175932642135737369644599480300154535299472418051677699042549324700957275390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d42c39ab958836cb
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (10602937305 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10602937305 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G036082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (10602937305 : Int) * (198827077554919957033635989222760509170825819945448157709171777097819737454103613416314691736191916176968129239939305447977 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (2108151037851188998720936169920585357768143703956805336318100776043617528417420928027141540629244486672208359314213757670145070081985 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G036082P01AtanDown * q11EdgeS003G036082P01AtanH0) = N3.frac (2108151037851188998720936169920585357768143703956805336318100776043617528417420928027141540629244486672208359314213757670145070081985) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (10602937305 : Int) * (2018897737140586064263917378412132626196407175932642135737369644599480300154535299472418051677699042549324700957275390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (21406246132108004010347016937003802686905505902665909468224630287298421458121119591715448178688893014809017174337864450416259765625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G036082P01AtanDown * q11EdgeS003G036082P01AtanP6) = N3.frac (21406246132108004010347016937003802686905505902665909468224630287298421458121119591715448178688893014809017174337864450416259765625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (21406246132108004010347016937003802686905505902665909468224630287298421458121119591715448178688893014809017174337864450416259765625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (21406246132108004010347016937003802686905505902665909468224630287298421458121119591715448178688893014809017174337864450416259765625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G036082P01AtanDown * q11EdgeS003G036082P01AtanP6) / (13 : Rat)) = N3.frac (21406246132108004010347016937003802686905505902665909468224630287298421458121119591715448178688893014809017174337864450416259765625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((2108151037851188998720936169920585357768143703956805336318100776043617528417420928027141540629244486672208359314213757670145070081985 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (21406246132108004010347016937003802686905505902665909468224630287298421458121119591715448178688893014809017174337864450416259765625 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (33131776876973837308388249657998001330289080997711246605008418405645939001474037667506327565432622135483385304980338364675567091658518412978486249875873958555 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G036082P01AtanDown * q11EdgeS003G036082P01AtanH0) - ((q11EdgeS003G036082P01AtanDown * q11EdgeS003G036082P01AtanP6) / (13 : Rat))) = N3.frac (33131776876973837308388249657998001330289080997711246605008418405645939001474037667506327565432622135483385304980338364675567091658518412978486249875873958555) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((2108151037851188998720936169920585357768143703956805336318100776043617528417420928027141540629244486672208359314213757670145070081985 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (21406246132108004010347016937003802686905505902665909468224630287298421458121119591715448178688893014809017174337864450416259765625 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (33131776876973837308388252954559905674921698591151854903594032189093848012024095774099391809389526686135802429159357882765091372247163261009611613979877864805 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G036082P01AtanDown * q11EdgeS003G036082P01AtanH0) + ((q11EdgeS003G036082P01AtanDown * q11EdgeS003G036082P01AtanP6) / (13 : Rat))) = N3.frac (33131776876973837308388252954559905674921698591151854903594032189093848012024095774099391809389526686135802429159357882765091372247163261009611613979877864805) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((5301468653 : Int) * 1099511627776 - (10602937305 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G036082P01AtanUp - q11EdgeS003G036082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((33131776876973837308388252954559905674921698591151854903594032189093848012024095774099391809389526686135802429159357882765091372247163261009611613979877864805 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (33131776880098707607254561178172884501944658063206201644401668311103864128609092884657977195129953095302357892290344640817619401765506684664579187571474330981 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G036082P01AtanDown * q11EdgeS003G036082P01AtanH0) + ((q11EdgeS003G036082P01AtanDown * q11EdgeS003G036082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G036082P01AtanUp - q11EdgeS003G036082P01AtanDown)) = N3.frac (33131776880098707607254561178172884501944658063206201644401668311103864128609092884657977195129953095302357892290344640817619401765506684664579187571474330981) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G036082P01AtanSeries.lo = N3.frac (33131776876973837308388249657998001330289080997711246605008418405645939001474037667506327565432622135483385304980338364675567091658518412978486249875873958555) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ebf99dadc4950a77
  have hBridge52 : q11EdgeS003G036082P01AtanSeries.hi = N3.frac (33131776880098707607254561178172884501944658063206201644401668311103864128609092884657977195129953095302357892290344640817619401765506684664579187571474330981) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d2a55087bee9080e
  have hInt53 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (33131776876973837308388249657998001330289080997711246605008418405645939001474037667506327565432622135483385304980338364675567091658518412978486249875873958555 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (33131776876973837308388249657998001330289080997711246605008418405645939001474037667506327565432622135483385304980338364675567091658518412978486249875873958555 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G036082P01AtanDown * q11EdgeS003G036082P01AtanH0) - ((q11EdgeS003G036082P01AtanDown * q11EdgeS003G036082P01AtanP6) / (13 : Rat))) = q11EdgeS003G036082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (33131776880098707607254561178172884501944658063206201644401668311103864128609092884657977195129953095302357892290344640817619401765506684664579187571474330981 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (33131776880098707607254561178172884501944658063206201644401668311103864128609092884657977195129953095302357892290344640817619401765506684664579187571474330981 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G036082P01AtanDown * q11EdgeS003G036082P01AtanH0) + ((q11EdgeS003G036082P01AtanDown * q11EdgeS003G036082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G036082P01AtanUp - q11EdgeS003G036082P01AtanDown)) = q11EdgeS003G036082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_14cf931c6f3ef698 : q11EdgeS003G036082P01AtanShifted.lo = N3.frac (417154845266958431864813238732077502858279467658387238737410165902377804679215357076390863203730821543529092022497325932711113283445223500189920789293843540558865247346458711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G036082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2a20f8a712d7121c : q11EdgeS003G036082P01AtanShifted.hi = N3.frac (417154845268448486141154664617261611352252465211914798804529742662145992126734141189224066689352457299065006819141595058494235306937016470170757680317153597666021334420455337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G036082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P01AtanShifted_exact : atanS q11EdgeS003G036082P01AtanReduced = q11EdgeS003G036082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G036082P01AtanReduced q11EdgeS003G036082P01AtanRatio q11EdgeS003G036082P01AtanIndex q11EdgeS003G036082P01AtanSeries q11EdgeS003G036082P01AtanShifted
    q11EdgeS003G036082P01AtanIndex_exact q11EdgeS003G036082P01AtanRatio_exact q11EdgeS003G036082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G036082P01AtanSeries.lo = N3.frac (33131776876973837308388249657998001330289080997711246605008418405645939001474037667506327565432622135483385304980338364675567091658518412978486249875873958555) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ebf99dadc4950a77
  have hBridge9 : q11EdgeS003G036082P01AtanSeries.hi = N3.frac (33131776880098707607254561178172884501944658063206201644401668311103864128609092884657977195129953095302357892290344640817619401765506684664579187571474330981) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d2a55087bee9080e
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (33131776876973837308388249657998001330289080997711246605008418405645939001474037667506327565432622135483385304980338364675567091658518412978486249875873958555 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (417154845266958431864813238732077502858279467658387238737410165902377804679215357076390863203730821543529092022497325932711113283445223500189920789293843540558865247346458711 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G036082P01AtanSeries.lo) = N3.frac (417154845266958431864813238732077502858279467658387238737410165902377804679215357076390863203730821543529092022497325932711113283445223500189920789293843540558865247346458711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (33131776880098707607254561178172884501944658063206201644401668311103864128609092884657977195129953095302357892290344640817619401765506684664579187571474330981 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (417154845268448486141154664617261611352252465211914798804529742662145992126734141189224066689352457299065006819141595058494235306937016470170757680317153597666021334420455337 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G036082P01AtanSeries.hi) = N3.frac (417154845268448486141154664617261611352252465211914798804529742662145992126734141189224066689352457299065006819141595058494235306937016470170757680317153597666021334420455337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G036082P01AtanShifted.lo = N3.frac (417154845266958431864813238732077502858279467658387238737410165902377804679215357076390863203730821543529092022497325932711113283445223500189920789293843540558865247346458711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_14cf931c6f3ef698
  have hBridge21 : q11EdgeS003G036082P01AtanShifted.hi = N3.frac (417154845268448486141154664617261611352252465211914798804529742662145992126734141189224066689352457299065006819141595058494235306937016470170757680317153597666021334420455337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2a20f8a712d7121c
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (417154845266958431864813238732077502858279467658387238737410165902377804679215357076390863203730821543529092022497325932711113283445223500189920789293843540558865247346458711 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (417154845266958431864813238732077502858279467658387238737410165902377804679215357076390863203730821543529092022497325932711113283445223500189920789293843540558865247346458711 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G036082P01AtanSeries.lo) = q11EdgeS003G036082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (417154845268448486141154664617261611352252465211914798804529742662145992126734141189224066689352457299065006819141595058494235306937016470170757680317153597666021334420455337 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (417154845268448486141154664617261611352252465211914798804529742662145992126734141189224066689352457299065006819141595058494235306937016470170757680317153597666021334420455337 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G036082P01AtanSeries.hi) = q11EdgeS003G036082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G036082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_9633404f1653f352 : q11EdgeS003G036082P01AtanPositive.lo = N3.frac (2156331041227162283855841849590004883862128958558299263183001626968144802782677153545065483055079470643899084958397637653753455299699883019507439206195617973832303080262434903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G036082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8cafcb4a75484f77 : q11EdgeS003G036082P01AtanPositive.hi = N3.frac (2156331041228652338140374935471449087385809963328137890128543350448135759865877874306559261366203804473030383161087481932806671250220895067188842281725006227055413807628844969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G036082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P01AtanPositive_exact : atanP q11EdgeS003G036082P01AtanMagnitude = q11EdgeS003G036082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G036082P01AtanMagnitude q11EdgeS003G036082P01AtanReduced q11EdgeS003G036082P01AtanShifted q11EdgeS003G036082P01AtanPositive
    q11EdgeS003G036082P01AtanReduced_exact q11EdgeS003G036082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082P01AtanMagnitude = N3.frac (11183873268431500841) (2910835459375000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2910835459375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2910835459374999999 rfl
  have hInt7 : (1 : Int) * 2910835459375000000 < (11183873268431500841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8273037809056500840 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G036082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G036082P01AtanShifted.lo = N3.frac (417154845266958431864813238732077502858279467658387238737410165902377804679215357076390863203730821543529092022497325932711113283445223500189920789293843540558865247346458711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_14cf931c6f3ef698
  have hBridge24 : q11EdgeS003G036082P01AtanShifted.hi = N3.frac (417154845268448486141154664617261611352252465211914798804529742662145992126734141189224066689352457299065006819141595058494235306937016470170757680317153597666021334420455337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2a20f8a712d7121c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (417154845268448486141154664617261611352252465211914798804529742662145992126734141189224066689352457299065006819141595058494235306937016470170757680317153597666021334420455337 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2156331041227162283855841849590004883862128958558299263183001626968144802782677153545065483055079470643899084958397637653753455299699883019507439206195617973832303080262434903 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G036082P01AtanShifted.hi) = N3.frac (2156331041227162283855841849590004883862128958558299263183001626968144802782677153545065483055079470643899084958397637653753455299699883019507439206195617973832303080262434903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (417154845266958431864813238732077502858279467658387238737410165902377804679215357076390863203730821543529092022497325932711113283445223500189920789293843540558865247346458711 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2156331041228652338140374935471449087385809963328137890128543350448135759865877874306559261366203804473030383161087481932806671250220895067188842281725006227055413807628844969 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G036082P01AtanShifted.lo) = N3.frac (2156331041228652338140374935471449087385809963328137890128543350448135759865877874306559261366203804473030383161087481932806671250220895067188842281725006227055413807628844969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G036082P01AtanPositive.lo = N3.frac (2156331041227162283855841849590004883862128958558299263183001626968144802782677153545065483055079470643899084958397637653753455299699883019507439206195617973832303080262434903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9633404f1653f352
  have hBridge46 : q11EdgeS003G036082P01AtanPositive.hi = N3.frac (2156331041228652338140374935471449087385809963328137890128543350448135759865877874306559261366203804473030383161087481932806671250220895067188842281725006227055413807628844969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8cafcb4a75484f77
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2156331041227162283855841849590004883862128958558299263183001626968144802782677153545065483055079470643899084958397637653753455299699883019507439206195617973832303080262434903 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2156331041227162283855841849590004883862128958558299263183001626968144802782677153545065483055079470643899084958397637653753455299699883019507439206195617973832303080262434903 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G036082P01AtanShifted.hi) = q11EdgeS003G036082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2156331041228652338140374935471449087385809963328137890128543350448135759865877874306559261366203804473030383161087481932806671250220895067188842281725006227055413807628844969 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2156331041228652338140374935471449087385809963328137890128543350448135759865877874306559261366203804473030383161087481932806671250220895067188842281725006227055413807628844969 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G036082P01AtanShifted.lo) = q11EdgeS003G036082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G036082P01AtanValue_exact : atanI q11EdgeS003G036082P01AtanArgument = q11EdgeS003G036082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G036082P01AtanArgument q11EdgeS003G036082P01AtanMagnitude q11EdgeS003G036082P01AtanPositive q11EdgeS003G036082P01AtanValue
    q11EdgeS003G036082P01AtanMagnitude_exact q11EdgeS003G036082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082P01AtanArgument = N3.frac (11183873268431500841) (2910835459375000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2910835459375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2910835459374999999 rfl
  have hInt7 : (0 : Int) * 2910835459375000000 ≤ (11183873268431500841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11183873268431500841 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G036082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G036082P01AtanPositive.lo = N3.frac (2156331041227162283855841849590004883862128958558299263183001626968144802782677153545065483055079470643899084958397637653753455299699883019507439206195617973832303080262434903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9633404f1653f352
  have hBridge10 : q11EdgeS003G036082P01AtanPositive.hi = N3.frac (2156331041228652338140374935471449087385809963328137890128543350448135759865877874306559261366203804473030383161087481932806671250220895067188842281725006227055413807628844969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8cafcb4a75484f77
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1447149328857 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2156331041227162283855841849590004883862128958558299263183001626968144802782677153545065483055079470643899084958397637653753455299699883019507439206195617973832303080262434903 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1087836857053613816834176784988916526150303495116941715972698462043970500168060439912414350839622676147519792712513369381413593782410073541313237733270916630328577462766665728 rfl
  have hInt13 : (2156331041227162283855841849590004883862128958558299263183001626968144802782677153545065483055079470643899084958397637653753455299699883019507439206195617973832303080262434903 : Int) * 1099511627776 < ((1447149328857 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 550495142198405189107424658273296849534125848927612211163688867688144464932479174806662330369492354506498992693330446158699643118805565681877690325211771369671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS003G036082P01AtanPositive.lo) = N3.frac (1447149328857) 1099511627776 := root129_rdn_cert (1447149328857 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1447149328859 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2156331041228652338140374935471449087385809963328137890128543350448135759865877874306559261366203804473030383161087481932806671250220895067188842281725006227055413807628844969 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1087836869663171128527695311769039668322363092805783078445647720622037083673983277354138126822284380361074872232432203726305388718280856537012660901623982979257458715938258943 rfl
  have hInt17 : (2156331041228652338140374935471449087385809963328137890128543350448135759865877874306559261366203804473030383161087481932806671250220895067188842281725006227055413807628844969 : Int) * 1099511627776 ≤ (1447149328859 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 550495129588847877413906131493173707362066251238770848690739609110077881426556337364938554386830650292943913173411611813807848182934782686178267156858705020742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS003G036082P01AtanPositive.hi) = N3.frac (1447149328859) 1099511627776 := root129_rup_cert (1447149328859 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G036082P01AtanValue.lo = N3.frac (1447149328857) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G036082P01AtanValue.hi = N3.frac (1447149328859) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1447149328857 : Int) * 1099511627776 = (1447149328857 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G036082P01AtanPositive.lo) = q11EdgeS003G036082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1447149328859 : Int) * 1099511627776 = (1447149328859 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G036082P01AtanPositive.hi) = q11EdgeS003G036082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G036082P01 : EV := ⟨⟨((41836693603 : Rat) / 1099511627776), ((41836693607 : Rat) / 1099511627776)⟩, ⟨((744819065427 : Rat) / 1099511627776), ((186204766357 : Rat) / 274877906944)⟩, ⟨((1447149328857 : Rat) / 1099511627776), ((1447149328859 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G036082P01AtU_exact : edge q11EdgeS003G036082P01U q11EdgeS003G036082Y = q11EdgeS003G036082P01 := by
  refine q11Edge082_exact q11EdgeS003G036082P01U q11EdgeS003G036082Y q11EdgeS003G036082P01LogArgument q11EdgeS003G036082P01AtanArgument q11EdgeS003G036082P01LogValue q11EdgeS003G036082P01AtanValue q11EdgeS003G036082P01
    q11EdgeS003G036082P01LogArgument_exact q11EdgeS003G036082P01AtanArgument_exact q11EdgeS003G036082P01LogValue_exact q11EdgeS003G036082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082P01U = N3.frac (78287112879020505887) (41089250991964002500) := rfl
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
  have hInt17 : 0 < (41089250991964002500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41089250991964002499 rfl
  have hInt18 : (0 : Int) * 41089250991964002500 ≤ (78287112879020505887 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 78287112879020505887 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G036082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (16435700396785601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16435700396785600 rfl
  have hInt22 : (0 : Int) * 16435700396785601 ≤ (8150339286250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8150339286250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G036082P01LogValue.lo = N3.frac (744819065427) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G036082P01LogValue.hi = N3.frac (186204766357) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (744819065427 : Int) * (1099511627776 : Int) = (744819065427 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P01LogValue.lo) = N3.frac (744819065427) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (186204766357 : Int) * (274877906944 : Int) = (186204766357 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P01LogValue.hi) = N3.frac (186204766357) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G036082P01AtanValue.lo = N3.frac (1447149328857) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G036082P01AtanValue.hi = N3.frac (1447149328859) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((744819065427 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-354692562349 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P01LogValue.lo) - (1 : Rat)) = N3.frac (-354692562349) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (41089250991964002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (45178109242270963083971133440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (78287112879020505887 : Int) * (-354692562349 : Int) * (45178109242270963083971133440000 : Int) = (-27767856665965181678374269048563 : Int) * 41089250991964002500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G036082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P01LogValue.lo) - (1 : Rat))) = N3.frac (-27767856665965181678374269048563) (45178109242270963083971133440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (16435700396785601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1129452731056774077099278336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (8150339286250000 : Int) * (1447149328857 : Int) * (1129452731056774077099278336 : Int) = (737172376753345494269765625 : Int) * 16435700396785601 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G036082Y * q11EdgeS003G036082P01AtanValue.lo) = N3.frac (737172376753345494269765625) (1129452731056774077099278336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (45178109242270963083971133440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1129452731056774077099278336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (45178109242270963083971133440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-27767856665965181678374269048563 : Int) * 1129452731056774077099278336 + (737172376753345494269765625 : Int) * 45178109242270963083971133440000) * (45178109242270963083971133440000 : Int) = (1719038404168638092416355951437 : Int) * 45178109242270963083971133440000 * 1129452731056774077099278336 := rfl
  have hBridge57 : ((q11EdgeS003G036082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082P01AtanValue.lo)) = N3.frac (1719038404168638092416355951437) (45178109242270963083971133440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((186204766357 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-88673140587 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P01LogValue.hi) - (1 : Rat)) = N3.frac (-88673140587) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (41089250991964002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11294527310567740770992783360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (78287112879020505887 : Int) * (-88673140587 : Int) * (11294527310567740770992783360000 : Int) = (-6941964166471723641373812135669 : Int) * 41089250991964002500 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS003G036082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P01LogValue.hi) - (1 : Rat))) = N3.frac (-6941964166471723641373812135669) (11294527310567740770992783360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (16435700396785601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1129452731056774077099278336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (8150339286250000 : Int) * (1447149328859 : Int) * (1129452731056774077099278336 : Int) = (737172376754364286680546875 : Int) * 16435700396785601 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G036082Y * q11EdgeS003G036082P01AtanValue.hi) = N3.frac (737172376754364286680546875) (1129452731056774077099278336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11294527310567740770992783360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1129452731056774077099278336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11294527310567740770992783360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-6941964166471723641373812135669 : Int) * 1129452731056774077099278336 + (737172376754364286680546875 : Int) * 11294527310567740770992783360000) * (11294527310567740770992783360000 : Int) = (429759601071919225431656614331 : Int) * 11294527310567740770992783360000 * 1129452731056774077099278336 := rfl
  have hBridge77 : ((q11EdgeS003G036082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082P01AtanValue.hi)) = N3.frac (429759601071919225431656614331) (11294527310567740770992783360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (45178109242270963083971133440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (41836693603 : Int) * 45178109242270963083971133440000 ≤ (1719038404168638092416355951437 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45163874553922783064813691994112 rfl
  have hInt80 : (1719038404168638092416355951437 : Int) * 1099511627776 < ((41836693603 : Int)+1) * 45178109242270963083971133440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14234688348180019157441445887 rfl
  have hBridge81 : (rdn ((q11EdgeS003G036082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082P01AtanValue.lo))) = N3.frac (41836693603) 1099511627776 := root129_rdn_cert (41836693603 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11294527310567740770992783360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((41836693607 : Int)-1) * 11294527310567740770992783360000 < (429759601071919225431656614331 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10128525455090570393899663097855 rfl
  have hInt84 : (429759601071919225431656614331 : Int) * 1099511627776 ≤ (41836693607 : Int) * 11294527310567740770992783360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1166001855477170377093120262144 rfl
  have hBridge85 : (rup ((q11EdgeS003G036082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082P01AtanValue.hi))) = N3.frac (41836693607) 1099511627776 := root129_rup_cert (41836693607 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G036082P01.g.lo = N3.frac (41836693603) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (41836693603 : Int) * 1099511627776 = (41836693603 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G036082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082P01AtanValue.lo))) = q11EdgeS003G036082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G036082P01.g.hi = N3.frac (41836693607) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (41836693607 : Int) * 1099511627776 = (41836693607 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G036082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082P01AtanValue.hi))) = q11EdgeS003G036082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G036082P01.l.lo = N3.frac (744819065427) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (744819065427 : Int) * 1099511627776 = (744819065427 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P01LogValue.lo) = q11EdgeS003G036082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G036082P01.l.hi = N3.frac (186204766357) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (186204766357 : Int) * 274877906944 = (186204766357 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P01LogValue.hi) = q11EdgeS003G036082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G036082P01.a.lo = N3.frac (1447149328857) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1447149328857 : Int) * 1099511627776 = (1447149328857 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G036082P01AtanValue.lo = q11EdgeS003G036082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G036082P01.a.hi = N3.frac (1447149328859) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1447149328859 : Int) * 1099511627776 = (1447149328859 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G036082P01AtanValue.hi = q11EdgeS003G036082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G036082P01_exact : edge (q11EdgeS003G036082X - pinnedEdge 1) q11EdgeS003G036082Y = q11EdgeS003G036082P01 := by
  rw [q11EdgeS003G036082P01U_exact]
  exact q11EdgeS003G036082P01AtU_exact

end Li2Lean.P0.Q11Data
end
