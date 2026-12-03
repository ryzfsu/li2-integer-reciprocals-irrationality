/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G015.Coordinates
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
def q11EdgeS000G015082P08U : Rat := ((5781010435220433787079 : Rat) / 5000706731023829605000)
def q11EdgeS000G015082P08LogArgument : Rat := ((33438612492937873429611625393215989907352241 : Rat) / 25007067809707036093241710360074456025000000)
def q11EdgeS000G015082P08AtanArgument : Rat := ((5781010435220433787079 : Rat) / 136128030950000000000)
theorem q11EdgeS000G015082P08U_exact : q11EdgeS000G015082X - pinnedEdge 8 = q11EdgeS000G015082P08U := by
  have hBridge1 : q11EdgeS000G015082X = N3.frac (12031893849000220793329) (5000706731023829605000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031893849000220793329 : Int) * 32 - (40 : Int) * 5000706731023829605000) * (5000706731023829605000 : Int) = (5781010435220433787079 : Int) * 5000706731023829605000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G015082X - pinnedEdge 8) = N3.frac (5781010435220433787079) (5000706731023829605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G015082P08U = N3.frac (5781010435220433787079) (5000706731023829605000) := rfl
  have hInt9 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5781010435220433787079 : Int) * 5000706731023829605000 = (5781010435220433787079 : Int) * 5000706731023829605000 := rfl
  have hBridge12 : (q11EdgeS000G015082X - pinnedEdge 8) = q11EdgeS000G015082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G015082P08LogArgument_exact : q11EdgeS000G015082P08U ^ 2 + q11EdgeS000G015082Y ^ 2 = q11EdgeS000G015082P08LogArgument := by
  have hBridge1 : q11EdgeS000G015082P08U = N3.frac (5781010435220433787079) (5000706731023829605000) := rfl
  have hInt2 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5781010435220433787079 : Int) * (5781010435220433787079 : Int) * (25007067809707036093241710360074456025000000 : Int) = (33420081652127549271709125393215989907352241 : Int) * 5000706731023829605000 * 5000706731023829605000 := rfl
  have hBridge6 : (q11EdgeS000G015082P08U * q11EdgeS000G015082P08U) = N3.frac (33420081652127549271709125393215989907352241) (25007067809707036093241710360074456025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P08U ^ 2) = (q11EdgeS000G015082P08U * q11EdgeS000G015082P08U) := pow_two q11EdgeS000G015082P08U
  have hBridge8 : (q11EdgeS000G015082P08U ^ 2) = N3.frac (33420081652127549271709125393215989907352241) (25007067809707036093241710360074456025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082Y = N3.frac (27225606190000000) (1000141346204765921) := rfl
  have hInt10 : (1000141346204765921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000141346204765921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000282712388281443729668414402978241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27225606190000000 : Int) * (27225606190000000 : Int) * (1000282712388281443729668414402978241 : Int) = (741233632412966316100000000000000 : Int) * 1000141346204765921 * 1000141346204765921 := rfl
  have hBridge14 : (q11EdgeS000G015082Y * q11EdgeS000G015082Y) = N3.frac (741233632412966316100000000000000) (1000282712388281443729668414402978241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G015082Y ^ 2) = (q11EdgeS000G015082Y * q11EdgeS000G015082Y) := pow_two q11EdgeS000G015082Y
  have hBridge16 : (q11EdgeS000G015082Y ^ 2) = N3.frac (741233632412966316100000000000000) (1000282712388281443729668414402978241) := hBridge15.trans hBridge14
  have hInt17 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000282712388281443729668414402978241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((33420081652127549271709125393215989907352241 : Int) * 1000282712388281443729668414402978241 + (741233632412966316100000000000000 : Int) * 25007067809707036093241710360074456025000000) * (25007067809707036093241710360074456025000000 : Int) = (33438612492937873429611625393215989907352241 : Int) * 25007067809707036093241710360074456025000000 * 1000282712388281443729668414402978241 := rfl
  have hBridge21 : ((q11EdgeS000G015082P08U ^ 2) + (q11EdgeS000G015082Y ^ 2)) = N3.frac (33438612492937873429611625393215989907352241) (25007067809707036093241710360074456025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G015082P08LogArgument = N3.frac (33438612492937873429611625393215989907352241) (25007067809707036093241710360074456025000000) := rfl
  have hInt23 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33438612492937873429611625393215989907352241 : Int) * 25007067809707036093241710360074456025000000 = (33438612492937873429611625393215989907352241 : Int) * 25007067809707036093241710360074456025000000 := rfl
  have hBridge26 : ((q11EdgeS000G015082P08U ^ 2) + (q11EdgeS000G015082Y ^ 2)) = q11EdgeS000G015082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G015082P08AtanArgument_exact : q11EdgeS000G015082P08U / q11EdgeS000G015082Y = q11EdgeS000G015082P08AtanArgument := by
  have hBridge1 : q11EdgeS000G015082P08U = N3.frac (5781010435220433787079) (5000706731023829605000) := rfl
  have hBridge2 : q11EdgeS000G015082Y = N3.frac (27225606190000000) (1000141346204765921) := rfl
  have hInt3 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000141346204765921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (136128030950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (27225606190000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5781010435220433787079 : Int) * 1000141346204765921 * (136128030950000000000 : Int) = (5781010435220433787079 : Int) * 5000706731023829605000 * (27225606190000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G015082P08U / q11EdgeS000G015082Y) = N3.frac (5781010435220433787079) (136128030950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G015082P08AtanArgument = N3.frac (5781010435220433787079) (136128030950000000000) := rfl
  have hInt10 : (136128030950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (136128030950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5781010435220433787079 : Int) * 136128030950000000000 = (5781010435220433787079 : Int) * 136128030950000000000 := rfl
  have hBridge13 : (q11EdgeS000G015082P08U / q11EdgeS000G015082Y) = q11EdgeS000G015082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G015082P08LogK : Int := 1
def q11EdgeS000G015082P08LogDown : Rat := ((735115038925 : Rat) / 1099511627776)
def q11EdgeS000G015082P08LogUp : Rat := ((367557519463 : Rat) / 549755813888)
def q11EdgeS000G015082P08LogY : Rat := ((-364396588851 : Rat) / 1834626666701)
theorem q11EdgeS000G015082P08LogK_exact : logRed q11EdgeS000G015082P08LogArgument = q11EdgeS000G015082P08LogK := by
  have hBridge1 : q11EdgeS000G015082P08LogArgument = N3.frac (33438612492937873429611625393215989907352241) (25007067809707036093241710360074456025000000) := rfl
  have hInt2 : (25007067809707036093241710360074456025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2211044440596621613999905344378243285398639 : Int) * 33438612492937873429611625393215989907352241 + (2956534481226776869347254266125443898083067 : Int) * 25007067809707036093241710360074456025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G015082P08LogArgument.num = (33438612492937873429611625393215989907352241 : Int) ∧ q11EdgeS000G015082P08LogArgument.den = (25007067809707036093241710360074456025000000 : Nat) := N3.canonical hInt2 (-2211044440596621613999905344378243285398639) (2956534481226776869347254266125443898083067) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 33438612492937873429611625393215989907352241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (33438612492937873429611625393215989907352241 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 33438612492937873429611625393215989907352241 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25007067809707036093241710360074456025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25007067809707036093241710360074456025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25007067809707036093241710360074456025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33438612492937873429611625393215989907352241 : Int) * 1 * (25007067809707036093241710360074456025000000 : Int) = (33438612492937873429611625393215989907352241 : Int) * 25007067809707036093241710360074456025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS000G015082P08LogArgument / pow2z (0 : Int)) = N3.frac (33438612492937873429611625393215989907352241) (25007067809707036093241710360074456025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (25007067809707036093241710360074456025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25007067809707036093241710360074456024999999 rfl
  have hInt41 : (4 : Int) * 25007067809707036093241710360074456025000000 < (33438612492937873429611625393215989907352241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 287566239985475915868034739350145622056722 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G015082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (144 : Int) - 144 = 0 := rfl
  have he : (Nat.log2 q11EdgeS000G015082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G015082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 33438612492937873429611625393215989907352241 : Int) - (Nat.log2 25007067809707036093241710360074456025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G015082P08LogArgument (0) he hBridge42
theorem q11EdgeS000G015082P08LogDown_exact : rdn (q11EdgeS000G015082P08LogArgument / pow2z q11EdgeS000G015082P08LogK) = q11EdgeS000G015082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G015082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G015082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G015082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P08LogArgument = N3.frac (33438612492937873429611625393215989907352241) (25007067809707036093241710360074456025000000) := rfl
  have hInt10 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50014135619414072186483420720148912050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33438612492937873429611625393215989907352241 : Int) * 1 * (50014135619414072186483420720148912050000000 : Int) = (33438612492937873429611625393215989907352241 : Int) * 25007067809707036093241710360074456025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082P08LogArgument / pow2z q11EdgeS000G015082P08LogK) = N3.frac (33438612492937873429611625393215989907352241) (50014135619414072186483420720148912050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50014135619414072186483420720148912050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (735115038925 : Int) * 50014135619414072186483420720148912050000000 ≤ (33438612492937873429611625393215989907352241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15205857972618314028630117151898385861446016 rfl
  have hInt18 : (33438612492937873429611625393215989907352241 : Int) * 1099511627776 < ((735115038925 : Int)+1) * 50014135619414072186483420720148912050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34808277646795758157853303568250526188553983 rfl
  have hBridge19 : (rdn (q11EdgeS000G015082P08LogArgument / pow2z q11EdgeS000G015082P08LogK)) = N3.frac (735115038925) 1099511627776 := root129_rdn_cert (735115038925 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G015082P08LogDown = N3.frac (735115038925) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (735115038925 : Int) * 1099511627776 = (735115038925 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G015082P08LogArgument / pow2z q11EdgeS000G015082P08LogK)) = q11EdgeS000G015082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G015082P08LogUp_exact : rup (q11EdgeS000G015082P08LogArgument / pow2z q11EdgeS000G015082P08LogK) = q11EdgeS000G015082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G015082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G015082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G015082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P08LogArgument = N3.frac (33438612492937873429611625393215989907352241) (25007067809707036093241710360074456025000000) := rfl
  have hInt10 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50014135619414072186483420720148912050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33438612492937873429611625393215989907352241 : Int) * 1 * (50014135619414072186483420720148912050000000 : Int) = (33438612492937873429611625393215989907352241 : Int) * 25007067809707036093241710360074456025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082P08LogArgument / pow2z q11EdgeS000G015082P08LogK) = N3.frac (33438612492937873429611625393215989907352241) (50014135619414072186483420720148912050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50014135619414072186483420720148912050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((735115038926 : Int)-1) * 50014135619414072186483420720148912050000000 < (33438612492937873429611625393215989907352241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15205857972618314028630117151898385861446015 rfl
  have hInt18 : (33438612492937873429611625393215989907352241 : Int) * 1099511627776 ≤ (735115038926 : Int) * 50014135619414072186483420720148912050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34808277646795758157853303568250526188553984 rfl
  have hBridge19 : (rup (q11EdgeS000G015082P08LogArgument / pow2z q11EdgeS000G015082P08LogK)) = N3.frac (735115038926) 1099511627776 := root129_rup_cert (735115038926 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G015082P08LogUp = N3.frac (367557519463) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (735115038926 : Int) * 549755813888 = (367557519463 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G015082P08LogArgument / pow2z q11EdgeS000G015082P08LogK)) = q11EdgeS000G015082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G015082P08LogY_exact : logCoordinate q11EdgeS000G015082P08LogDown = q11EdgeS000G015082P08LogY := by
  have hBridge1 : q11EdgeS000G015082P08LogDown = N3.frac (735115038925) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((735115038925 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-364396588851 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G015082P08LogDown - (1 : Rat)) = N3.frac (-364396588851) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((735115038925 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1834626666701 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G015082P08LogDown + (1 : Rat)) = N3.frac (1834626666701) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1834626666701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1834626666701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-364396588851 : Int) * 1099511627776 * (1834626666701 : Int) = (-364396588851 : Int) * 1099511627776 * (1834626666701 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G015082P08LogDown - (1 : Rat)) / (q11EdgeS000G015082P08LogDown + (1 : Rat))) = N3.frac (-364396588851) (1834626666701) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G015082P08LogDown = ((q11EdgeS000G015082P08LogDown - (1 : Rat)) / (q11EdgeS000G015082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G015082P08LogDown = N3.frac (-364396588851) (1834626666701) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G015082P08LogY = N3.frac (-364396588851) (1834626666701) := rfl
  have hInt23 : (1834626666701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1834626666701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-364396588851 : Int) * 1834626666701 = (-364396588851 : Int) * 1834626666701 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G015082P08LogDown = q11EdgeS000G015082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G015082P08LogH0 : Rat := ((168557802896348328186968747154005058548799971905778698338105116348768693416039225096343139334420770479172249416784222852296812 : Rat) / 166317423047871870855626935650704749874987686469687841737617577835159202789470213695742465003836583685072418519032688286045385)
def q11EdgeS000G015082P08LogH1 : Rat := ((50616755844780587542329847971778012932506961802708113422550427098828219207536858058946587108233638081 : Rat) / 148239382929126787039686272014500205951178256547011585322753597468868284273583427597390613708942909155)
def q11EdgeS000G015082P08LogH2 : Rat := ((3021499276200941630849468840112769848473199385075101558935623887362228500832 : Rat) / 14680705958057049171605986227007351978482020232132566756142763397813539827385)
def q11EdgeS000G015082P08LogH3 : Rat := ((128565975987943759118754863640392150050986535032871 : Rat) / 872331454037311920736761612239213534081363984523677)
def q11EdgeS000G015082P08LogH4 : Rat := ((38219468933570846201959220 : Rat) / 333219645610871792080116699)
def q11EdgeS000G015082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G015082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G015082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G015082P08LogP1 : Rat := ((132784873966244737500201 : Rat) / 3365855006170422142223401)
def q11EdgeS000G015082P08LogP2 : Rat := ((17631822754231499445393947265778336634475040401 : Rat) / 11328979922562492477100800158950825117939792006801)
def q11EdgeS000G015082P08LogP3 : Rat := ((2341239362215795815268691914874744367459371459282044381229669220620601 : Rat) / 38131703787161166679496068122097018125927325278266407158812372461853350201)
def q11EdgeS000G015082P08LogP4 : Rat := ((310881173636635658893724351782470827955946695670864675548775456560042839179682363850582240801 : Rat) / 128345786085824058043018417328571606884137018655421285993726058414604575128643660257481050830253601)
def q11EdgeS000G015082P08LogP5 : Rat := ((41280317459818912127759938275249902969184052433835068901836524414321358545120096862934823423676645913058001767901001 : Rat) / 431993306617849015209420612079752597077890094726461926591214487883530396855766788820110298711263853727460827322162826717001)
def q11EdgeS000G015082P08LogP6 : Rat := ((5481401751188626357770452068599289032148152305005171090690620625005707625078788301172727427958929698720117721035845640686436295587585601201 : Rat) / 1454026833711801261534782846824533477252499633836181857009108070325614983479097510680651497780622796827260671633006939652431950443490635887546740401)
theorem q11EdgeS000G015082P08LogH6_exact : hsum (q11EdgeS000G015082P08LogY ^ 2) 6 0 = q11EdgeS000G015082P08LogH6 := by
  have hBridge1 : q11EdgeS000G015082P08LogY = N3.frac (-364396588851) (1834626666701) := rfl
  have hInt2 : (1834626666701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834626666701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365855006170422142223401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364396588851 : Int) * (-364396588851 : Int) * (3365855006170422142223401 : Int) = (132784873966244737500201 : Int) * 1834626666701 * 1834626666701 := rfl
  have hBridge6 : (q11EdgeS000G015082P08LogY * q11EdgeS000G015082P08LogY) = N3.frac (132784873966244737500201) (3365855006170422142223401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P08LogY ^ 2) = (q11EdgeS000G015082P08LogY * q11EdgeS000G015082P08LogY) := pow_two q11EdgeS000G015082P08LogY
  have hBridge8 : (q11EdgeS000G015082P08LogY ^ 2) = N3.frac (132784873966244737500201) (3365855006170422142223401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G015082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G015082P08LogH5_exact : hsum (q11EdgeS000G015082P08LogY ^ 2) 5 1 = q11EdgeS000G015082P08LogH5 := by
  have hBridge1 : q11EdgeS000G015082P08LogY = N3.frac (-364396588851) (1834626666701) := rfl
  have hInt2 : (1834626666701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834626666701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365855006170422142223401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364396588851 : Int) * (-364396588851 : Int) * (3365855006170422142223401 : Int) = (132784873966244737500201 : Int) * 1834626666701 * 1834626666701 := rfl
  have hBridge6 : (q11EdgeS000G015082P08LogY * q11EdgeS000G015082P08LogY) = N3.frac (132784873966244737500201) (3365855006170422142223401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P08LogY ^ 2) = (q11EdgeS000G015082P08LogY * q11EdgeS000G015082P08LogY) := pow_two q11EdgeS000G015082P08LogY
  have hBridge8 : (q11EdgeS000G015082P08LogY ^ 2) = N3.frac (132784873966244737500201) (3365855006170422142223401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3365855006170422142223401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132784873966244737500201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3365855006170422142223401 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G015082P08LogY ^ 2) * q11EdgeS000G015082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G015082P08LogY ^ 2) * q11EdgeS000G015082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G015082P08LogY ^ 2) * q11EdgeS000G015082P08LogH6)) = q11EdgeS000G015082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082P08LogY ^ 2) 5 0 q11EdgeS000G015082P08LogH6 q11EdgeS000G015082P08LogH5 q11EdgeS000G015082P08LogH6_exact hBridge32
theorem q11EdgeS000G015082P08LogH4_exact : hsum (q11EdgeS000G015082P08LogY ^ 2) 4 2 = q11EdgeS000G015082P08LogH4 := by
  have hBridge1 : q11EdgeS000G015082P08LogY = N3.frac (-364396588851) (1834626666701) := rfl
  have hInt2 : (1834626666701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834626666701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365855006170422142223401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364396588851 : Int) * (-364396588851 : Int) * (3365855006170422142223401 : Int) = (132784873966244737500201 : Int) * 1834626666701 * 1834626666701 := rfl
  have hBridge6 : (q11EdgeS000G015082P08LogY * q11EdgeS000G015082P08LogY) = N3.frac (132784873966244737500201) (3365855006170422142223401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P08LogY ^ 2) = (q11EdgeS000G015082P08LogY * q11EdgeS000G015082P08LogY) := pow_two q11EdgeS000G015082P08LogY
  have hBridge8 : (q11EdgeS000G015082P08LogY ^ 2) = N3.frac (132784873966244737500201) (3365855006170422142223401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P08LogH4 = N3.frac (38219468933570846201959220) (333219645610871792080116699) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3365855006170422142223401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37024405067874643564457411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132784873966244737500201 : Int) * (1 : Int) * (37024405067874643564457411 : Int) = (132784873966244737500201 : Int) * 3365855006170422142223401 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G015082P08LogY ^ 2) * q11EdgeS000G015082P08LogH5) = N3.frac (132784873966244737500201) (37024405067874643564457411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37024405067874643564457411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (333219645610871792080116699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37024405067874643564457411 + (132784873966244737500201 : Int) * 9) * (333219645610871792080116699 : Int) = (38219468933570846201959220 : Int) * 9 * 37024405067874643564457411 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G015082P08LogY ^ 2) * q11EdgeS000G015082P08LogH5)) = N3.frac (38219468933570846201959220) (333219645610871792080116699) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (333219645610871792080116699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (333219645610871792080116699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38219468933570846201959220 : Int) * 333219645610871792080116699 = (38219468933570846201959220 : Int) * 333219645610871792080116699 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G015082P08LogY ^ 2) * q11EdgeS000G015082P08LogH5)) = q11EdgeS000G015082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082P08LogY ^ 2) 4 1 q11EdgeS000G015082P08LogH5 q11EdgeS000G015082P08LogH4 q11EdgeS000G015082P08LogH5_exact hBridge32
theorem q11EdgeS000G015082P08LogH3_exact : hsum (q11EdgeS000G015082P08LogY ^ 2) 3 3 = q11EdgeS000G015082P08LogH3 := by
  have hBridge1 : q11EdgeS000G015082P08LogY = N3.frac (-364396588851) (1834626666701) := rfl
  have hInt2 : (1834626666701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834626666701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365855006170422142223401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364396588851 : Int) * (-364396588851 : Int) * (3365855006170422142223401 : Int) = (132784873966244737500201 : Int) * 1834626666701 * 1834626666701 := rfl
  have hBridge6 : (q11EdgeS000G015082P08LogY * q11EdgeS000G015082P08LogY) = N3.frac (132784873966244737500201) (3365855006170422142223401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P08LogY ^ 2) = (q11EdgeS000G015082P08LogY * q11EdgeS000G015082P08LogY) := pow_two q11EdgeS000G015082P08LogY
  have hBridge8 : (q11EdgeS000G015082P08LogY ^ 2) = N3.frac (132784873966244737500201) (3365855006170422142223401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P08LogH3 = N3.frac (128565975987943759118754863640392150050986535032871) (872331454037311920736761612239213534081363984523677) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082P08LogH4 = N3.frac (38219468933570846201959220) (333219645610871792080116699) := rfl
  have hInt19 : (3365855006170422142223401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (333219645610871792080116699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (124618779148187417248108801748459076297337712074811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132784873966244737500201 : Int) * (38219468933570846201959220 : Int) * (124618779148187417248108801748459076297337712074811 : Int) = (563885262822334552949437413133296250521260422580 : Int) * 3365855006170422142223401 * 333219645610871792080116699 := rfl
  have hBridge23 : ((q11EdgeS000G015082P08LogY ^ 2) * q11EdgeS000G015082P08LogH4) = N3.frac (563885262822334552949437413133296250521260422580) (124618779148187417248108801748459076297337712074811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (124618779148187417248108801748459076297337712074811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (872331454037311920736761612239213534081363984523677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 124618779148187417248108801748459076297337712074811 + (563885262822334552949437413133296250521260422580 : Int) * 7) * (872331454037311920736761612239213534081363984523677 : Int) = (128565975987943759118754863640392150050986535032871 : Int) * 7 * 124618779148187417248108801748459076297337712074811 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G015082P08LogY ^ 2) * q11EdgeS000G015082P08LogH4)) = N3.frac (128565975987943759118754863640392150050986535032871) (872331454037311920736761612239213534081363984523677) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (872331454037311920736761612239213534081363984523677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (872331454037311920736761612239213534081363984523677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (128565975987943759118754863640392150050986535032871 : Int) * 872331454037311920736761612239213534081363984523677 = (128565975987943759118754863640392150050986535032871 : Int) * 872331454037311920736761612239213534081363984523677 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G015082P08LogY ^ 2) * q11EdgeS000G015082P08LogH4)) = q11EdgeS000G015082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082P08LogY ^ 2) 3 2 q11EdgeS000G015082P08LogH4 q11EdgeS000G015082P08LogH3 q11EdgeS000G015082P08LogH4_exact hBridge32
theorem q11EdgeS000G015082P08LogH2_exact : hsum (q11EdgeS000G015082P08LogY ^ 2) 2 4 = q11EdgeS000G015082P08LogH2 := by
  have hBridge1 : q11EdgeS000G015082P08LogY = N3.frac (-364396588851) (1834626666701) := rfl
  have hInt2 : (1834626666701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834626666701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365855006170422142223401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364396588851 : Int) * (-364396588851 : Int) * (3365855006170422142223401 : Int) = (132784873966244737500201 : Int) * 1834626666701 * 1834626666701 := rfl
  have hBridge6 : (q11EdgeS000G015082P08LogY * q11EdgeS000G015082P08LogY) = N3.frac (132784873966244737500201) (3365855006170422142223401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P08LogY ^ 2) = (q11EdgeS000G015082P08LogY * q11EdgeS000G015082P08LogY) := pow_two q11EdgeS000G015082P08LogY
  have hBridge8 : (q11EdgeS000G015082P08LogY ^ 2) = N3.frac (132784873966244737500201) (3365855006170422142223401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P08LogH2 = N3.frac (3021499276200941630849468840112769848473199385075101558935623887362228500832) (14680705958057049171605986227007351978482020232132566756142763397813539827385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082P08LogH3 = N3.frac (128565975987943759118754863640392150050986535032871) (872331454037311920736761612239213534081363984523677) := rfl
  have hInt19 : (3365855006170422142223401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (872331454037311920736761612239213534081363984523677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2936141191611409834321197245401470395696404046426513351228552679562707965477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132784873966244737500201 : Int) * (128565975987943759118754863640392150050986535032871 : Int) * (2936141191611409834321197245401470395696404046426513351228552679562707965477 : Int) = (17071616917906359305654318942259890555359067729717641541414241559904107071 : Int) * 3365855006170422142223401 * 872331454037311920736761612239213534081363984523677 := rfl
  have hBridge23 : ((q11EdgeS000G015082P08LogY ^ 2) * q11EdgeS000G015082P08LogH3) = N3.frac (17071616917906359305654318942259890555359067729717641541414241559904107071) (2936141191611409834321197245401470395696404046426513351228552679562707965477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2936141191611409834321197245401470395696404046426513351228552679562707965477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14680705958057049171605986227007351978482020232132566756142763397813539827385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2936141191611409834321197245401470395696404046426513351228552679562707965477 + (17071616917906359305654318942259890555359067729717641541414241559904107071 : Int) * 5) * (14680705958057049171605986227007351978482020232132566756142763397813539827385 : Int) = (3021499276200941630849468840112769848473199385075101558935623887362228500832 : Int) * 5 * 2936141191611409834321197245401470395696404046426513351228552679562707965477 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G015082P08LogY ^ 2) * q11EdgeS000G015082P08LogH3)) = N3.frac (3021499276200941630849468840112769848473199385075101558935623887362228500832) (14680705958057049171605986227007351978482020232132566756142763397813539827385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14680705958057049171605986227007351978482020232132566756142763397813539827385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14680705958057049171605986227007351978482020232132566756142763397813539827385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3021499276200941630849468840112769848473199385075101558935623887362228500832 : Int) * 14680705958057049171605986227007351978482020232132566756142763397813539827385 = (3021499276200941630849468840112769848473199385075101558935623887362228500832 : Int) * 14680705958057049171605986227007351978482020232132566756142763397813539827385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G015082P08LogY ^ 2) * q11EdgeS000G015082P08LogH3)) = q11EdgeS000G015082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082P08LogY ^ 2) 2 3 q11EdgeS000G015082P08LogH3 q11EdgeS000G015082P08LogH2 q11EdgeS000G015082P08LogH3_exact hBridge32
theorem q11EdgeS000G015082P08LogH1_exact : hsum (q11EdgeS000G015082P08LogY ^ 2) 1 5 = q11EdgeS000G015082P08LogH1 := by
  have hBridge1 : q11EdgeS000G015082P08LogY = N3.frac (-364396588851) (1834626666701) := rfl
  have hInt2 : (1834626666701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834626666701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365855006170422142223401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364396588851 : Int) * (-364396588851 : Int) * (3365855006170422142223401 : Int) = (132784873966244737500201 : Int) * 1834626666701 * 1834626666701 := rfl
  have hBridge6 : (q11EdgeS000G015082P08LogY * q11EdgeS000G015082P08LogY) = N3.frac (132784873966244737500201) (3365855006170422142223401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P08LogY ^ 2) = (q11EdgeS000G015082P08LogY * q11EdgeS000G015082P08LogY) := pow_two q11EdgeS000G015082P08LogY
  have hBridge8 : (q11EdgeS000G015082P08LogY ^ 2) = N3.frac (132784873966244737500201) (3365855006170422142223401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P08LogH1 = N3.frac (50616755844780587542329847971778012932506961802708113422550427098828219207536858058946587108233638081) (148239382929126787039686272014500205951178256547011585322753597468868284273583427597390613708942909155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082P08LogH2 = N3.frac (3021499276200941630849468840112769848473199385075101558935623887362228500832) (14680705958057049171605986227007351978482020232132566756142763397813539827385) := rfl
  have hInt19 : (3365855006170422142223401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14680705958057049171605986227007351978482020232132566756142763397813539827385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49413127643042262346562090671500068650392752182337195107584532489622761424527809199130204569647636385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132784873966244737500201 : Int) * (3021499276200941630849468840112769848473199385075101558935623887362228500832 : Int) * (49413127643042262346562090671500068650392752182337195107584532489622761424527809199130204569647636385 : Int) = (401209400579441731922585766759314760704736540123639438321964869735152594336349619938794179528667232 : Int) * 3365855006170422142223401 * 14680705958057049171605986227007351978482020232132566756142763397813539827385 := rfl
  have hBridge23 : ((q11EdgeS000G015082P08LogY ^ 2) * q11EdgeS000G015082P08LogH2) = N3.frac (401209400579441731922585766759314760704736540123639438321964869735152594336349619938794179528667232) (49413127643042262346562090671500068650392752182337195107584532489622761424527809199130204569647636385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49413127643042262346562090671500068650392752182337195107584532489622761424527809199130204569647636385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (148239382929126787039686272014500205951178256547011585322753597468868284273583427597390613708942909155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 49413127643042262346562090671500068650392752182337195107584532489622761424527809199130204569647636385 + (401209400579441731922585766759314760704736540123639438321964869735152594336349619938794179528667232 : Int) * 3) * (148239382929126787039686272014500205951178256547011585322753597468868284273583427597390613708942909155 : Int) = (50616755844780587542329847971778012932506961802708113422550427098828219207536858058946587108233638081 : Int) * 3 * 49413127643042262346562090671500068650392752182337195107584532489622761424527809199130204569647636385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G015082P08LogY ^ 2) * q11EdgeS000G015082P08LogH2)) = N3.frac (50616755844780587542329847971778012932506961802708113422550427098828219207536858058946587108233638081) (148239382929126787039686272014500205951178256547011585322753597468868284273583427597390613708942909155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (148239382929126787039686272014500205951178256547011585322753597468868284273583427597390613708942909155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (148239382929126787039686272014500205951178256547011585322753597468868284273583427597390613708942909155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50616755844780587542329847971778012932506961802708113422550427098828219207536858058946587108233638081 : Int) * 148239382929126787039686272014500205951178256547011585322753597468868284273583427597390613708942909155 = (50616755844780587542329847971778012932506961802708113422550427098828219207536858058946587108233638081 : Int) * 148239382929126787039686272014500205951178256547011585322753597468868284273583427597390613708942909155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G015082P08LogY ^ 2) * q11EdgeS000G015082P08LogH2)) = q11EdgeS000G015082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082P08LogY ^ 2) 1 4 q11EdgeS000G015082P08LogH2 q11EdgeS000G015082P08LogH1 q11EdgeS000G015082P08LogH2_exact hBridge32
theorem q11EdgeS000G015082P08LogH0_exact : hsum (q11EdgeS000G015082P08LogY ^ 2) 0 6 = q11EdgeS000G015082P08LogH0 := by
  have hBridge1 : q11EdgeS000G015082P08LogY = N3.frac (-364396588851) (1834626666701) := rfl
  have hInt2 : (1834626666701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834626666701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365855006170422142223401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364396588851 : Int) * (-364396588851 : Int) * (3365855006170422142223401 : Int) = (132784873966244737500201 : Int) * 1834626666701 * 1834626666701 := rfl
  have hBridge6 : (q11EdgeS000G015082P08LogY * q11EdgeS000G015082P08LogY) = N3.frac (132784873966244737500201) (3365855006170422142223401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P08LogY ^ 2) = (q11EdgeS000G015082P08LogY * q11EdgeS000G015082P08LogY) := pow_two q11EdgeS000G015082P08LogY
  have hBridge8 : (q11EdgeS000G015082P08LogY ^ 2) = N3.frac (132784873966244737500201) (3365855006170422142223401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P08LogH0 = N3.frac (168557802896348328186968747154005058548799971905778698338105116348768693416039225096343139334420770479172249416784222852296812) (166317423047871870855626935650704749874987686469687841737617577835159202789470213695742465003836583685072418519032688286045385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082P08LogH1 = N3.frac (50616755844780587542329847971778012932506961802708113422550427098828219207536858058946587108233638081) (148239382929126787039686272014500205951178256547011585322753597468868284273583427597390613708942909155) := rfl
  have hInt19 : (3365855006170422142223401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (148239382929126787039686272014500205951178256547011585322753597468868284273583427597390613708942909155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (166317423047871870855626935650704749874987686469687841737617577835159202789470213695742465003836583685072418519032688286045385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132784873966244737500201 : Int) * (50616755844780587542329847971778012932506961802708113422550427098828219207536858058946587108233638081 : Int) * (166317423047871870855626935650704749874987686469687841737617577835159202789470213695742465003836583685072418519032688286045385 : Int) = (2240379848476457331341811503300308673812285436090856600487538513609490626569011400600674330584186794099830897751534566251427 : Int) * 3365855006170422142223401 * 148239382929126787039686272014500205951178256547011585322753597468868284273583427597390613708942909155 := rfl
  have hBridge23 : ((q11EdgeS000G015082P08LogY ^ 2) * q11EdgeS000G015082P08LogH1) = N3.frac (2240379848476457331341811503300308673812285436090856600487538513609490626569011400600674330584186794099830897751534566251427) (166317423047871870855626935650704749874987686469687841737617577835159202789470213695742465003836583685072418519032688286045385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (166317423047871870855626935650704749874987686469687841737617577835159202789470213695742465003836583685072418519032688286045385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (166317423047871870855626935650704749874987686469687841737617577835159202789470213695742465003836583685072418519032688286045385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 166317423047871870855626935650704749874987686469687841737617577835159202789470213695742465003836583685072418519032688286045385 + (2240379848476457331341811503300308673812285436090856600487538513609490626569011400600674330584186794099830897751534566251427 : Int) * 1) * (166317423047871870855626935650704749874987686469687841737617577835159202789470213695742465003836583685072418519032688286045385 : Int) = (168557802896348328186968747154005058548799971905778698338105116348768693416039225096343139334420770479172249416784222852296812 : Int) * 1 * 166317423047871870855626935650704749874987686469687841737617577835159202789470213695742465003836583685072418519032688286045385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G015082P08LogY ^ 2) * q11EdgeS000G015082P08LogH1)) = N3.frac (168557802896348328186968747154005058548799971905778698338105116348768693416039225096343139334420770479172249416784222852296812) (166317423047871870855626935650704749874987686469687841737617577835159202789470213695742465003836583685072418519032688286045385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (166317423047871870855626935650704749874987686469687841737617577835159202789470213695742465003836583685072418519032688286045385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (166317423047871870855626935650704749874987686469687841737617577835159202789470213695742465003836583685072418519032688286045385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (168557802896348328186968747154005058548799971905778698338105116348768693416039225096343139334420770479172249416784222852296812 : Int) * 166317423047871870855626935650704749874987686469687841737617577835159202789470213695742465003836583685072418519032688286045385 = (168557802896348328186968747154005058548799971905778698338105116348768693416039225096343139334420770479172249416784222852296812 : Int) * 166317423047871870855626935650704749874987686469687841737617577835159202789470213695742465003836583685072418519032688286045385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G015082P08LogY ^ 2) * q11EdgeS000G015082P08LogH1)) = q11EdgeS000G015082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082P08LogY ^ 2) 0 5 q11EdgeS000G015082P08LogH1 q11EdgeS000G015082P08LogH0 q11EdgeS000G015082P08LogH1_exact hBridge32
theorem q11EdgeS000G015082P08LogP0_exact : (q11EdgeS000G015082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G015082P08LogP0 := by
  have hBridge1 : q11EdgeS000G015082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G015082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G015082P08LogP1_exact : (q11EdgeS000G015082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G015082P08LogP1 := by
  have hBridge1 : q11EdgeS000G015082P08LogP1 = N3.frac (132784873966244737500201) (3365855006170422142223401) := rfl
  have hBridge2 : q11EdgeS000G015082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G015082P08LogY = N3.frac (-364396588851) (1834626666701) := rfl
  have hInt4 : (1834626666701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834626666701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365855006170422142223401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364396588851 : Int) * (-364396588851 : Int) * (3365855006170422142223401 : Int) = (132784873966244737500201 : Int) * 1834626666701 * 1834626666701 := rfl
  have hBridge8 : (q11EdgeS000G015082P08LogY * q11EdgeS000G015082P08LogY) = N3.frac (132784873966244737500201) (3365855006170422142223401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P08LogY ^ 2) = (q11EdgeS000G015082P08LogY * q11EdgeS000G015082P08LogY) := pow_two q11EdgeS000G015082P08LogY
  have hBridge10 : (q11EdgeS000G015082P08LogY ^ 2) = N3.frac (132784873966244737500201) (3365855006170422142223401) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365855006170422142223401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3365855006170422142223401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (132784873966244737500201 : Int) * (3365855006170422142223401 : Int) = (132784873966244737500201 : Int) * 1 * 3365855006170422142223401 := rfl
  have hBridge15 : (q11EdgeS000G015082P08LogP0 * (q11EdgeS000G015082P08LogY ^ 2)) = N3.frac (132784873966244737500201) (3365855006170422142223401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3365855006170422142223401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3365855006170422142223401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (132784873966244737500201 : Int) * 3365855006170422142223401 = (132784873966244737500201 : Int) * 3365855006170422142223401 := rfl
  have hBridge19 : (q11EdgeS000G015082P08LogP0 * (q11EdgeS000G015082P08LogY ^ 2)) = q11EdgeS000G015082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P08LogY ^ 2) 0 q11EdgeS000G015082P08LogP0 q11EdgeS000G015082P08LogP1 q11EdgeS000G015082P08LogP0_exact hBridge19
theorem q11EdgeS000G015082P08LogP2_exact : (q11EdgeS000G015082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G015082P08LogP2 := by
  have hBridge1 : q11EdgeS000G015082P08LogP2 = N3.frac (17631822754231499445393947265778336634475040401) (11328979922562492477100800158950825117939792006801) := rfl
  have hBridge2 : q11EdgeS000G015082P08LogP1 = N3.frac (132784873966244737500201) (3365855006170422142223401) := rfl
  have hBridge3 : q11EdgeS000G015082P08LogY = N3.frac (-364396588851) (1834626666701) := rfl
  have hInt4 : (1834626666701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834626666701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365855006170422142223401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364396588851 : Int) * (-364396588851 : Int) * (3365855006170422142223401 : Int) = (132784873966244737500201 : Int) * 1834626666701 * 1834626666701 := rfl
  have hBridge8 : (q11EdgeS000G015082P08LogY * q11EdgeS000G015082P08LogY) = N3.frac (132784873966244737500201) (3365855006170422142223401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P08LogY ^ 2) = (q11EdgeS000G015082P08LogY * q11EdgeS000G015082P08LogY) := pow_two q11EdgeS000G015082P08LogY
  have hBridge10 : (q11EdgeS000G015082P08LogY ^ 2) = N3.frac (132784873966244737500201) (3365855006170422142223401) := hBridge9.trans hBridge8
  have hInt11 : (3365855006170422142223401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365855006170422142223401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11328979922562492477100800158950825117939792006801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (132784873966244737500201 : Int) * (132784873966244737500201 : Int) * (11328979922562492477100800158950825117939792006801 : Int) = (17631822754231499445393947265778336634475040401 : Int) * 3365855006170422142223401 * 3365855006170422142223401 := rfl
  have hBridge15 : (q11EdgeS000G015082P08LogP1 * (q11EdgeS000G015082P08LogY ^ 2)) = N3.frac (17631822754231499445393947265778336634475040401) (11328979922562492477100800158950825117939792006801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11328979922562492477100800158950825117939792006801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11328979922562492477100800158950825117939792006801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17631822754231499445393947265778336634475040401 : Int) * 11328979922562492477100800158950825117939792006801 = (17631822754231499445393947265778336634475040401 : Int) * 11328979922562492477100800158950825117939792006801 := rfl
  have hBridge19 : (q11EdgeS000G015082P08LogP1 * (q11EdgeS000G015082P08LogY ^ 2)) = q11EdgeS000G015082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P08LogY ^ 2) 1 q11EdgeS000G015082P08LogP1 q11EdgeS000G015082P08LogP2 q11EdgeS000G015082P08LogP1_exact hBridge19
theorem q11EdgeS000G015082P08LogP3_exact : (q11EdgeS000G015082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G015082P08LogP3 := by
  have hBridge1 : q11EdgeS000G015082P08LogP3 = N3.frac (2341239362215795815268691914874744367459371459282044381229669220620601) (38131703787161166679496068122097018125927325278266407158812372461853350201) := rfl
  have hBridge2 : q11EdgeS000G015082P08LogP2 = N3.frac (17631822754231499445393947265778336634475040401) (11328979922562492477100800158950825117939792006801) := rfl
  have hBridge3 : q11EdgeS000G015082P08LogY = N3.frac (-364396588851) (1834626666701) := rfl
  have hInt4 : (1834626666701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834626666701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365855006170422142223401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364396588851 : Int) * (-364396588851 : Int) * (3365855006170422142223401 : Int) = (132784873966244737500201 : Int) * 1834626666701 * 1834626666701 := rfl
  have hBridge8 : (q11EdgeS000G015082P08LogY * q11EdgeS000G015082P08LogY) = N3.frac (132784873966244737500201) (3365855006170422142223401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P08LogY ^ 2) = (q11EdgeS000G015082P08LogY * q11EdgeS000G015082P08LogY) := pow_two q11EdgeS000G015082P08LogY
  have hBridge10 : (q11EdgeS000G015082P08LogY ^ 2) = N3.frac (132784873966244737500201) (3365855006170422142223401) := hBridge9.trans hBridge8
  have hInt11 : (11328979922562492477100800158950825117939792006801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365855006170422142223401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38131703787161166679496068122097018125927325278266407158812372461853350201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17631822754231499445393947265778336634475040401 : Int) * (132784873966244737500201 : Int) * (38131703787161166679496068122097018125927325278266407158812372461853350201 : Int) = (2341239362215795815268691914874744367459371459282044381229669220620601 : Int) * 11328979922562492477100800158950825117939792006801 * 3365855006170422142223401 := rfl
  have hBridge15 : (q11EdgeS000G015082P08LogP2 * (q11EdgeS000G015082P08LogY ^ 2)) = N3.frac (2341239362215795815268691914874744367459371459282044381229669220620601) (38131703787161166679496068122097018125927325278266407158812372461853350201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38131703787161166679496068122097018125927325278266407158812372461853350201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (38131703787161166679496068122097018125927325278266407158812372461853350201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2341239362215795815268691914874744367459371459282044381229669220620601 : Int) * 38131703787161166679496068122097018125927325278266407158812372461853350201 = (2341239362215795815268691914874744367459371459282044381229669220620601 : Int) * 38131703787161166679496068122097018125927325278266407158812372461853350201 := rfl
  have hBridge19 : (q11EdgeS000G015082P08LogP2 * (q11EdgeS000G015082P08LogY ^ 2)) = q11EdgeS000G015082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P08LogY ^ 2) 2 q11EdgeS000G015082P08LogP2 q11EdgeS000G015082P08LogP3 q11EdgeS000G015082P08LogP2_exact hBridge19
theorem q11EdgeS000G015082P08LogP4_exact : (q11EdgeS000G015082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G015082P08LogP4 := by
  have hBridge1 : q11EdgeS000G015082P08LogP4 = N3.frac (310881173636635658893724351782470827955946695670864675548775456560042839179682363850582240801) (128345786085824058043018417328571606884137018655421285993726058414604575128643660257481050830253601) := rfl
  have hBridge2 : q11EdgeS000G015082P08LogP3 = N3.frac (2341239362215795815268691914874744367459371459282044381229669220620601) (38131703787161166679496068122097018125927325278266407158812372461853350201) := rfl
  have hBridge3 : q11EdgeS000G015082P08LogY = N3.frac (-364396588851) (1834626666701) := rfl
  have hInt4 : (1834626666701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834626666701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365855006170422142223401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364396588851 : Int) * (-364396588851 : Int) * (3365855006170422142223401 : Int) = (132784873966244737500201 : Int) * 1834626666701 * 1834626666701 := rfl
  have hBridge8 : (q11EdgeS000G015082P08LogY * q11EdgeS000G015082P08LogY) = N3.frac (132784873966244737500201) (3365855006170422142223401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P08LogY ^ 2) = (q11EdgeS000G015082P08LogY * q11EdgeS000G015082P08LogY) := pow_two q11EdgeS000G015082P08LogY
  have hBridge10 : (q11EdgeS000G015082P08LogY ^ 2) = N3.frac (132784873966244737500201) (3365855006170422142223401) := hBridge9.trans hBridge8
  have hInt11 : (38131703787161166679496068122097018125927325278266407158812372461853350201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365855006170422142223401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (128345786085824058043018417328571606884137018655421285993726058414604575128643660257481050830253601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2341239362215795815268691914874744367459371459282044381229669220620601 : Int) * (132784873966244737500201 : Int) * (128345786085824058043018417328571606884137018655421285993726058414604575128643660257481050830253601 : Int) = (310881173636635658893724351782470827955946695670864675548775456560042839179682363850582240801 : Int) * 38131703787161166679496068122097018125927325278266407158812372461853350201 * 3365855006170422142223401 := rfl
  have hBridge15 : (q11EdgeS000G015082P08LogP3 * (q11EdgeS000G015082P08LogY ^ 2)) = N3.frac (310881173636635658893724351782470827955946695670864675548775456560042839179682363850582240801) (128345786085824058043018417328571606884137018655421285993726058414604575128643660257481050830253601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (128345786085824058043018417328571606884137018655421285993726058414604575128643660257481050830253601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (128345786085824058043018417328571606884137018655421285993726058414604575128643660257481050830253601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (310881173636635658893724351782470827955946695670864675548775456560042839179682363850582240801 : Int) * 128345786085824058043018417328571606884137018655421285993726058414604575128643660257481050830253601 = (310881173636635658893724351782470827955946695670864675548775456560042839179682363850582240801 : Int) * 128345786085824058043018417328571606884137018655421285993726058414604575128643660257481050830253601 := rfl
  have hBridge19 : (q11EdgeS000G015082P08LogP3 * (q11EdgeS000G015082P08LogY ^ 2)) = q11EdgeS000G015082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P08LogY ^ 2) 3 q11EdgeS000G015082P08LogP3 q11EdgeS000G015082P08LogP4 q11EdgeS000G015082P08LogP3_exact hBridge19
theorem q11EdgeS000G015082P08LogP5_exact : (q11EdgeS000G015082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G015082P08LogP5 := by
  have hBridge1 : q11EdgeS000G015082P08LogP5 = N3.frac (41280317459818912127759938275249902969184052433835068901836524414321358545120096862934823423676645913058001767901001) (431993306617849015209420612079752597077890094726461926591214487883530396855766788820110298711263853727460827322162826717001) := rfl
  have hBridge2 : q11EdgeS000G015082P08LogP4 = N3.frac (310881173636635658893724351782470827955946695670864675548775456560042839179682363850582240801) (128345786085824058043018417328571606884137018655421285993726058414604575128643660257481050830253601) := rfl
  have hBridge3 : q11EdgeS000G015082P08LogY = N3.frac (-364396588851) (1834626666701) := rfl
  have hInt4 : (1834626666701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834626666701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365855006170422142223401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364396588851 : Int) * (-364396588851 : Int) * (3365855006170422142223401 : Int) = (132784873966244737500201 : Int) * 1834626666701 * 1834626666701 := rfl
  have hBridge8 : (q11EdgeS000G015082P08LogY * q11EdgeS000G015082P08LogY) = N3.frac (132784873966244737500201) (3365855006170422142223401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P08LogY ^ 2) = (q11EdgeS000G015082P08LogY * q11EdgeS000G015082P08LogY) := pow_two q11EdgeS000G015082P08LogY
  have hBridge10 : (q11EdgeS000G015082P08LogY ^ 2) = N3.frac (132784873966244737500201) (3365855006170422142223401) := hBridge9.trans hBridge8
  have hInt11 : (128345786085824058043018417328571606884137018655421285993726058414604575128643660257481050830253601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365855006170422142223401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (431993306617849015209420612079752597077890094726461926591214487883530396855766788820110298711263853727460827322162826717001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (310881173636635658893724351782470827955946695670864675548775456560042839179682363850582240801 : Int) * (132784873966244737500201 : Int) * (431993306617849015209420612079752597077890094726461926591214487883530396855766788820110298711263853727460827322162826717001 : Int) = (41280317459818912127759938275249902969184052433835068901836524414321358545120096862934823423676645913058001767901001 : Int) * 128345786085824058043018417328571606884137018655421285993726058414604575128643660257481050830253601 * 3365855006170422142223401 := rfl
  have hBridge15 : (q11EdgeS000G015082P08LogP4 * (q11EdgeS000G015082P08LogY ^ 2)) = N3.frac (41280317459818912127759938275249902969184052433835068901836524414321358545120096862934823423676645913058001767901001) (431993306617849015209420612079752597077890094726461926591214487883530396855766788820110298711263853727460827322162826717001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (431993306617849015209420612079752597077890094726461926591214487883530396855766788820110298711263853727460827322162826717001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (431993306617849015209420612079752597077890094726461926591214487883530396855766788820110298711263853727460827322162826717001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41280317459818912127759938275249902969184052433835068901836524414321358545120096862934823423676645913058001767901001 : Int) * 431993306617849015209420612079752597077890094726461926591214487883530396855766788820110298711263853727460827322162826717001 = (41280317459818912127759938275249902969184052433835068901836524414321358545120096862934823423676645913058001767901001 : Int) * 431993306617849015209420612079752597077890094726461926591214487883530396855766788820110298711263853727460827322162826717001 := rfl
  have hBridge19 : (q11EdgeS000G015082P08LogP4 * (q11EdgeS000G015082P08LogY ^ 2)) = q11EdgeS000G015082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P08LogY ^ 2) 4 q11EdgeS000G015082P08LogP4 q11EdgeS000G015082P08LogP5 q11EdgeS000G015082P08LogP4_exact hBridge19
theorem q11EdgeS000G015082P08LogP6_exact : (q11EdgeS000G015082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G015082P08LogP6 := by
  have hBridge1 : q11EdgeS000G015082P08LogP6 = N3.frac (5481401751188626357770452068599289032148152305005171090690620625005707625078788301172727427958929698720117721035845640686436295587585601201) (1454026833711801261534782846824533477252499633836181857009108070325614983479097510680651497780622796827260671633006939652431950443490635887546740401) := rfl
  have hBridge2 : q11EdgeS000G015082P08LogP5 = N3.frac (41280317459818912127759938275249902969184052433835068901836524414321358545120096862934823423676645913058001767901001) (431993306617849015209420612079752597077890094726461926591214487883530396855766788820110298711263853727460827322162826717001) := rfl
  have hBridge3 : q11EdgeS000G015082P08LogY = N3.frac (-364396588851) (1834626666701) := rfl
  have hInt4 : (1834626666701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834626666701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365855006170422142223401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364396588851 : Int) * (-364396588851 : Int) * (3365855006170422142223401 : Int) = (132784873966244737500201 : Int) * 1834626666701 * 1834626666701 := rfl
  have hBridge8 : (q11EdgeS000G015082P08LogY * q11EdgeS000G015082P08LogY) = N3.frac (132784873966244737500201) (3365855006170422142223401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P08LogY ^ 2) = (q11EdgeS000G015082P08LogY * q11EdgeS000G015082P08LogY) := pow_two q11EdgeS000G015082P08LogY
  have hBridge10 : (q11EdgeS000G015082P08LogY ^ 2) = N3.frac (132784873966244737500201) (3365855006170422142223401) := hBridge9.trans hBridge8
  have hInt11 : (431993306617849015209420612079752597077890094726461926591214487883530396855766788820110298711263853727460827322162826717001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365855006170422142223401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1454026833711801261534782846824533477252499633836181857009108070325614983479097510680651497780622796827260671633006939652431950443490635887546740401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41280317459818912127759938275249902969184052433835068901836524414321358545120096862934823423676645913058001767901001 : Int) * (132784873966244737500201 : Int) * (1454026833711801261534782846824533477252499633836181857009108070325614983479097510680651497780622796827260671633006939652431950443490635887546740401 : Int) = (5481401751188626357770452068599289032148152305005171090690620625005707625078788301172727427958929698720117721035845640686436295587585601201 : Int) * 431993306617849015209420612079752597077890094726461926591214487883530396855766788820110298711263853727460827322162826717001 * 3365855006170422142223401 := rfl
  have hBridge15 : (q11EdgeS000G015082P08LogP5 * (q11EdgeS000G015082P08LogY ^ 2)) = N3.frac (5481401751188626357770452068599289032148152305005171090690620625005707625078788301172727427958929698720117721035845640686436295587585601201) (1454026833711801261534782846824533477252499633836181857009108070325614983479097510680651497780622796827260671633006939652431950443490635887546740401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1454026833711801261534782846824533477252499633836181857009108070325614983479097510680651497780622796827260671633006939652431950443490635887546740401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1454026833711801261534782846824533477252499633836181857009108070325614983479097510680651497780622796827260671633006939652431950443490635887546740401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5481401751188626357770452068599289032148152305005171090690620625005707625078788301172727427958929698720117721035845640686436295587585601201 : Int) * 1454026833711801261534782846824533477252499633836181857009108070325614983479097510680651497780622796827260671633006939652431950443490635887546740401 = (5481401751188626357770452068599289032148152305005171090690620625005707625078788301172727427958929698720117721035845640686436295587585601201 : Int) * 1454026833711801261534782846824533477252499633836181857009108070325614983479097510680651497780622796827260671633006939652431950443490635887546740401 := rfl
  have hBridge19 : (q11EdgeS000G015082P08LogP5 * (q11EdgeS000G015082P08LogY ^ 2)) = q11EdgeS000G015082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P08LogY ^ 2) 5 q11EdgeS000G015082P08LogP5 q11EdgeS000G015082P08LogP6 q11EdgeS000G015082P08LogP5_exact hBridge19
def q11EdgeS000G015082P08LogPositive : QI := ⟨((319466177881 : Rat) / 1099511627776), ((4991659083 : Rat) / 17179869184)⟩
theorem q11EdgeS000G015082P08LogPositive_exact : logPos q11EdgeS000G015082P08LogArgument q11EdgeS000G015082P08LogK = q11EdgeS000G015082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G015082P08LogArgument q11EdgeS000G015082P08LogK q11EdgeS000G015082P08LogDown q11EdgeS000G015082P08LogUp q11EdgeS000G015082P08LogY q11EdgeS000G015082P08LogH0 q11EdgeS000G015082P08LogP6 q11EdgeS000G015082P08LogPositive
    q11EdgeS000G015082P08LogDown_exact q11EdgeS000G015082P08LogUp_exact q11EdgeS000G015082P08LogY_exact q11EdgeS000G015082P08LogH0_exact q11EdgeS000G015082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082P08LogDown = N3.frac (735115038925) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G015082P08LogUp = N3.frac (367557519463) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G015082P08LogY = N3.frac (-364396588851) (1834626666701) := rfl
  have hBridge7 : q11EdgeS000G015082P08LogH0 = N3.frac (168557802896348328186968747154005058548799971905778698338105116348768693416039225096343139334420770479172249416784222852296812) (166317423047871870855626935650704749874987686469687841737617577835159202789470213695742465003836583685072418519032688286045385) := rfl
  have hBridge8 : q11EdgeS000G015082P08LogP6 = N3.frac (5481401751188626357770452068599289032148152305005171090690620625005707625078788301172727427958929698720117721035845640686436295587585601201) (1454026833711801261534782846824533477252499633836181857009108070325614983479097510680651497780622796827260671633006939652431950443490635887546740401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (735115038925 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 735115038924 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G015082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1834626666701 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1834626666700 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-364396588851 : Int) * 1 < (0 : Int) * 1834626666701 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 364396588850 rfl
  have hBridge16 : q11EdgeS000G015082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G015082P08LogY) = N3.frac (364396588851) (1834626666701) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-364396588851) (1834626666701))
  have hInt18 : (1834626666701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (166317423047871870855626935650704749874987686469687841737617577835159202789470213695742465003836583685072418519032688286045385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (305130379460617242379599593762443477704656605681303083363072160664783547855310239214346156765325856702663850319365363837086613495754224885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-364396588851 : Int) * (168557802896348328186968747154005058548799971905778698338105116348768693416039225096343139334420770479172249416784222852296812 : Int) * (305130379460617242379599593762443477704656605681303083363072160664783547855310239214346156765325856702663850319365363837086613495754224885 : Int) = (-61421888399648538715628064812664557697981246081990391249304447068561783894824916196320791807659531292533568429536744993291959903382043012 : Int) * 1834626666701 * 166317423047871870855626935650704749874987686469687841737617577835159202789470213695742465003836583685072418519032688286045385 := rfl
  have hBridge22 : (q11EdgeS000G015082P08LogY * q11EdgeS000G015082P08LogH0) = N3.frac (-61421888399648538715628064812664557697981246081990391249304447068561783894824916196320791807659531292533568429536744993291959903382043012) (305130379460617242379599593762443477704656605681303083363072160664783547855310239214346156765325856702663850319365363837086613495754224885) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (305130379460617242379599593762443477704656605681303083363072160664783547855310239214346156765325856702663850319365363837086613495754224885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (305130379460617242379599593762443477704656605681303083363072160664783547855310239214346156765325856702663850319365363837086613495754224885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-61421888399648538715628064812664557697981246081990391249304447068561783894824916196320791807659531292533568429536744993291959903382043012 : Int) * (305130379460617242379599593762443477704656605681303083363072160664783547855310239214346156765325856702663850319365363837086613495754224885 : Int) = (-122843776799297077431256129625329115395962492163980782498608894137123567789649832392641583615319062585067136859073489986583919806764086024 : Int) * 1 * 305130379460617242379599593762443477704656605681303083363072160664783547855310239214346156765325856702663850319365363837086613495754224885 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G015082P08LogY * q11EdgeS000G015082P08LogH0)) = N3.frac (-122843776799297077431256129625329115395962492163980782498608894137123567789649832392641583615319062585067136859073489986583919806764086024) (305130379460617242379599593762443477704656605681303083363072160664783547855310239214346156765325856702663850319365363837086613495754224885) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1834626666701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1454026833711801261534782846824533477252499633836181857009108070325614983479097510680651497780622796827260671633006939652431950443490635887546740401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2667596403226491163736125381639565316001138210945097353813472152458561308838157850127790403068307101091009204486894028064142292730373243981476763018224398087101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (364396588851 : Int) * (5481401751188626357770452068599289032148152305005171090690620625005707625078788301172727427958929698720117721035845640686436295587585601201 : Int) * (2667596403226491163736125381639565316001138210945097353813472152458561308838157850127790403068307101091009204486894028064142292730373243981476763018224398087101 : Int) = (1997404100255033279439941051477777572918603976806297279363301317532225490984150877063707117700240827538528038114618157762316004215632935780608448810051 : Int) * 1834626666701 * 1454026833711801261534782846824533477252499633836181857009108070325614983479097510680651497780622796827260671633006939652431950443490635887546740401 := rfl
  have hBridge32 : ((-q11EdgeS000G015082P08LogY) * q11EdgeS000G015082P08LogP6) = N3.frac (1997404100255033279439941051477777572918603976806297279363301317532225490984150877063707117700240827538528038114618157762316004215632935780608448810051) (2667596403226491163736125381639565316001138210945097353813472152458561308838157850127790403068307101091009204486894028064142292730373243981476763018224398087101) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1834626666701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1834626666701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3365855006170422142223401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-364396588851 : Int) * (-364396588851 : Int) * (3365855006170422142223401 : Int) = (132784873966244737500201 : Int) * 1834626666701 * 1834626666701 := rfl
  have hBridge37 : (q11EdgeS000G015082P08LogY * q11EdgeS000G015082P08LogY) = N3.frac (132784873966244737500201) (3365855006170422142223401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G015082P08LogY ^ 2) = (q11EdgeS000G015082P08LogY * q11EdgeS000G015082P08LogY) := pow_two q11EdgeS000G015082P08LogY
  have hBridge39 : (q11EdgeS000G015082P08LogY ^ 2) = N3.frac (132784873966244737500201) (3365855006170422142223401) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3365855006170422142223401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3365855006170422142223401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3365855006170422142223401 - (132784873966244737500201 : Int) * 1) * (3365855006170422142223401 : Int) = (3233070132204177404723200 : Int) * 1 * 3365855006170422142223401 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G015082P08LogY ^ 2)) = N3.frac (3233070132204177404723200) (3365855006170422142223401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2667596403226491163736125381639565316001138210945097353813472152458561308838157850127790403068307101091009204486894028064142292730373243981476763018224398087101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3365855006170422142223401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2562358224057788585979641797208606047812804980073221551158759705280527288138639993801184881593063177657742624706411385525238263524384280732987367166703776563200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3233070132204177404723200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1997404100255033279439941051477777572918603976806297279363301317532225490984150877063707117700240827538528038114618157762316004215632935780608448810051 : Int) * 3365855006170422142223401 * (2562358224057788585979641797208606047812804980073221551158759705280527288138639993801184881593063177657742624706411385525238263524384280732987367166703776563200 : Int) = (1997404100255033279439941051477777572918603976806297279363301317532225490984150877063707117700240827538528038114618157762316004215632935780608448810051 : Int) * 2667596403226491163736125381639565316001138210945097353813472152458561308838157850127790403068307101091009204486894028064142292730373243981476763018224398087101 * (3233070132204177404723200 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G015082P08LogY) * q11EdgeS000G015082P08LogP6) / ((1 : Rat) - (q11EdgeS000G015082P08LogY ^ 2))) = N3.frac (1997404100255033279439941051477777572918603976806297279363301317532225490984150877063707117700240827538528038114618157762316004215632935780608448810051) (2562358224057788585979641797208606047812804980073221551158759705280527288138639993801184881593063177657742624706411385525238263524384280732987367166703776563200) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2562358224057788585979641797208606047812804980073221551158759705280527288138639993801184881593063177657742624706411385525238263524384280732987367166703776563200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1281179112028894292989820898604303023906402490036610775579379852640263644069319996900592440796531588828871312353205692762619131762192140366493683583351888281600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1997404100255033279439941051477777572918603976806297279363301317532225490984150877063707117700240827538528038114618157762316004215632935780608448810051 : Int) * (1281179112028894292989820898604303023906402490036610775579379852640263644069319996900592440796531588828871312353205692762619131762192140366493683583351888281600 : Int) = (1997404100255033279439941051477777572918603976806297279363301317532225490984150877063707117700240827538528038114618157762316004215632935780608448810051 : Int) * 1 * 2562358224057788585979641797208606047812804980073221551158759705280527288138639993801184881593063177657742624706411385525238263524384280732987367166703776563200 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G015082P08LogY) * q11EdgeS000G015082P08LogP6) / ((1 : Rat) - (q11EdgeS000G015082P08LogY ^ 2)))) = N3.frac (1997404100255033279439941051477777572918603976806297279363301317532225490984150877063707117700240827538528038114618157762316004215632935780608448810051) (1281179112028894292989820898604303023906402490036610775579379852640263644069319996900592440796531588828871312353205692762619131762192140366493683583351888281600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G015082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G015082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G015082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G015082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((367557519463 : Int) * 1099511627776 - (735115038925 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G015082P08LogUp - q11EdgeS000G015082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (735115038925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (735115038925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (735115038925 : Int) = (1 : Int) * 1099511627776 * (735115038925 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G015082P08LogUp - q11EdgeS000G015082P08LogDown) / q11EdgeS000G015082P08LogDown) = N3.frac (1) (735115038925) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (305130379460617242379599593762443477704656605681303083363072160664783547855310239214346156765325856702663850319365363837086613495754224885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1281179112028894292989820898604303023906402490036610775579379852640263644069319996900592440796531588828871312353205692762619131762192140366493683583351888281600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (98650791626224860560216209192531332840792991732819029719612248653300300593337639761345617941332932339823091051196838342721673145688794808220013635918095397683200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-122843776799297077431256129625329115395962492163980782498608894137123567789649832392641583615319062585067136859073489986583919806764086024 : Int) * 1281179112028894292989820898604303023906402490036610775579379852640263644069319996900592440796531588828871312353205692762619131762192140366493683583351888281600 - (1997404100255033279439941051477777572918603976806297279363301317532225490984150877063707117700240827538528038114618157762316004215632935780608448810051 : Int) * 305130379460617242379599593762443477704656605681303083363072160664783547855310239214346156765325856702663850319365363837086613495754224885) * (98650791626224860560216209192531332840792991732819029719612248653300300593337639761345617941332932339823091051196838342721673145688794808220013635918095397683200 : Int) = (-39716254723496502036753762677827903469882804232717744624486166510347163343303042224372826097936254555458788069942466624800042572287814887309715924813329429229607 : Int) * 305130379460617242379599593762443477704656605681303083363072160664783547855310239214346156765325856702663850319365363837086613495754224885 * 1281179112028894292989820898604303023906402490036610775579379852640263644069319996900592440796531588828871312353205692762619131762192140366493683583351888281600 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G015082P08LogY * q11EdgeS000G015082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G015082P08LogY) * q11EdgeS000G015082P08LogP6) / ((1 : Rat) - (q11EdgeS000G015082P08LogY ^ 2))))) = N3.frac (-39716254723496502036753762677827903469882804232717744624486166510347163343303042224372826097936254555458788069942466624800042572287814887309715924813329429229607) (98650791626224860560216209192531332840792991732819029719612248653300300593337639761345617941332932339823091051196838342721673145688794808220013635918095397683200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G015082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (98650791626224860560216209192531332840792991732819029719612248653300300593337639761345617941332932339823091051196838342721673145688794808220013635918095397683200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1881614525341508113102268394327761322799548945099239916221852276865011226526978297449982031656893393322431393646179930548127615846420189060592911451684864000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-39716254723496502036753762677827903469882804232717744624486166510347163343303042224372826097936254555458788069942466624800042572287814887309715924813329429229607 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 98650791626224860560216209192531332840792991732819029719612248653300300593337639761345617941332932339823091051196838342721673145688794808220013635918095397683200) * (1881614525341508113102268394327761322799548945099239916221852276865011226526978297449982031656893393322431393646179930548127615846420189060592911451684864000000000000000000000 : Int) = (546708361668165629345546628423179858533573223946653835897020891707625141745694121132189090125565090397970667715301971570532534170446761151910386561649776783401464952488767413 : Int) * 98650791626224860560216209192531332840792991732819029719612248653300300593337639761345617941332932339823091051196838342721673145688794808220013635918095397683200 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G015082P08LogY * q11EdgeS000G015082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G015082P08LogY) * q11EdgeS000G015082P08LogP6) / ((1 : Rat) - (q11EdgeS000G015082P08LogY ^ 2))))) + ((q11EdgeS000G015082P08LogK : Rat) * L2.lo)) = N3.frac (546708361668165629345546628423179858533573223946653835897020891707625141745694121132189090125565090397970667715301971570532534170446761151910386561649776783401464952488767413) (1881614525341508113102268394327761322799548945099239916221852276865011226526978297449982031656893393322431393646179930548127615846420189060592911451684864000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (305130379460617242379599593762443477704656605681303083363072160664783547855310239214346156765325856702663850319365363837086613495754224885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1281179112028894292989820898604303023906402490036610775579379852640263644069319996900592440796531588828871312353205692762619131762192140366493683583351888281600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (98650791626224860560216209192531332840792991732819029719612248653300300593337639761345617941332932339823091051196838342721673145688794808220013635918095397683200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-122843776799297077431256129625329115395962492163980782498608894137123567789649832392641583615319062585067136859073489986583919806764086024 : Int) * 1281179112028894292989820898604303023906402490036610775579379852640263644069319996900592440796531588828871312353205692762619131762192140366493683583351888281600 + (1997404100255033279439941051477777572918603976806297279363301317532225490984150877063707117700240827538528038114618157762316004215632935780608448810051 : Int) * 305130379460617242379599593762443477704656605681303083363072160664783547855310239214346156765325856702663850319365363837086613495754224885) * (98650791626224860560216209192531332840792991732819029719612248653300300593337639761345617941332932339823091051196838342721673145688794808220013635918095397683200 : Int) = (-39716254415896270597478637644076981542305058003252732196316385488398760443340316612813591030125358429621700629009148755148846276891150238102243814599628312481753 : Int) * 305130379460617242379599593762443477704656605681303083363072160664783547855310239214346156765325856702663850319365363837086613495754224885 * 1281179112028894292989820898604303023906402490036610775579379852640263644069319996900592440796531588828871312353205692762619131762192140366493683583351888281600 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G015082P08LogY * q11EdgeS000G015082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G015082P08LogY) * q11EdgeS000G015082P08LogP6) / ((1 : Rat) - (q11EdgeS000G015082P08LogY ^ 2))))) = N3.frac (-39716254415896270597478637644076981542305058003252732196316385488398760443340316612813591030125358429621700629009148755148846276891150238102243814599628312481753) (98650791626224860560216209192531332840792991732819029719612248653300300593337639761345617941332932339823091051196838342721673145688794808220013635918095397683200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (98650791626224860560216209192531332840792991732819029719612248653300300593337639761345617941332932339823091051196838342721673145688794808220013635918095397683200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (735115038925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (98650791626224860560216209192531332840792991732819029719612248653300300593337639761345617941332932339823091051196838342721673145688794808220013635918095397683200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-39716254415896270597478637644076981542305058003252732196316385488398760443340316612813591030125358429621700629009148755148846276891150238102243814599628312481753 : Int) * 735115038925 + (1 : Int) * 98650791626224860560216209192531332840792991732819029719612248653300300593337639761345617941332932339823091051196838342721673145688794808220013635918095397683200) * (98650791626224860560216209192531332840792991732819029719612248653300300593337639761345617941332932339823091051196838342721673145688794808220013635918095397683200 : Int) = (-39716254415762072837396776915655187189891916977482235656841281279327824725028042390021152408187740153543071385993865695108847465432034403029357375612374105919449 : Int) * 98650791626224860560216209192531332840792991732819029719612248653300300593337639761345617941332932339823091051196838342721673145688794808220013635918095397683200 * 735115038925 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G015082P08LogY * q11EdgeS000G015082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G015082P08LogY) * q11EdgeS000G015082P08LogP6) / ((1 : Rat) - (q11EdgeS000G015082P08LogY ^ 2))))) + ((q11EdgeS000G015082P08LogUp - q11EdgeS000G015082P08LogDown) / q11EdgeS000G015082P08LogDown)) = N3.frac (-39716254415762072837396776915655187189891916977482235656841281279327824725028042390021152408187740153543071385993865695108847465432034403029357375612374105919449) (98650791626224860560216209192531332840792991732819029719612248653300300593337639761345617941332932339823091051196838342721673145688794808220013635918095397683200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G015082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (98650791626224860560216209192531332840792991732819029719612248653300300593337639761345617941332932339823091051196838342721673145688794808220013635918095397683200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1881614525341508113102268394327761322799548945099239916221852276865011226526978297449982031656893393322431393646179930548127615846420189060592911451684864000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-39716254415762072837396776915655187189891916977482235656841281279327824725028042390021152408187740153543071385993865695108847465432034403029357375612374105919449 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 98650791626224860560216209192531332840792991732819029719612248653300300593337639761345617941332932339823091051196838342721673145688794808220013635918095397683200) * (1881614525341508113102268394327761322799548945099239916221852276865011226526978297449982031656893393322431393646179930548127615846420189060592911451684864000000000000000000000 : Int) = (546708367537734057374714500924532953407976289903304384841220992086656468955064011021047389196721631109889733226813466436541639812898568605506124445153578474807295595874046027 : Int) * 98650791626224860560216209192531332840792991732819029719612248653300300593337639761345617941332932339823091051196838342721673145688794808220013635918095397683200 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G015082P08LogY * q11EdgeS000G015082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G015082P08LogY) * q11EdgeS000G015082P08LogP6) / ((1 : Rat) - (q11EdgeS000G015082P08LogY ^ 2))))) + ((q11EdgeS000G015082P08LogUp - q11EdgeS000G015082P08LogDown) / q11EdgeS000G015082P08LogDown)) + ((q11EdgeS000G015082P08LogK : Rat) * L2.hi)) = N3.frac (546708367537734057374714500924532953407976289903304384841220992086656468955064011021047389196721631109889733226813466436541639812898568605506124445153578474807295595874046027) (1881614525341508113102268394327761322799548945099239916221852276865011226526978297449982031656893393322431393646179930548127615846420189060592911451684864000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1881614525341508113102268394327761322799548945099239916221852276865011226526978297449982031656893393322431393646179930548127615846420189060592911451684864000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (319466177881 : Int) * 1881614525341508113102268394327761322799548945099239916221852276865011226526978297449982031656893393322431393646179930548127615846420189060592911451684864000000000000000000000 ≤ (546708361668165629345546628423179858533573223946653835897020891707625141745694121132189090125565090397970667715301971570532534170446761151910386561649776783401464952488767413 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 291300748563505387162264260273935605633859821902024810267402353301238746464458128633562824315751316764030836277939085433353691783044603329303147365504924013939160623494463488 rfl
  have hInt115 : (546708361668165629345546628423179858533573223946653835897020891707625141745694121132189090125565090397970667715301971570532534170446761151910386561649776783401464952488767413 : Int) * 1099511627776 < ((319466177881 : Int)+1) * 1881614525341508113102268394327761322799548945099239916221852276865011226526978297449982031656893393322431393646179930548127615846420189060592911451684864000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1590313776778002725940004134053825717165689123197215105954449923563772480062520168816419207341142076558400557368240845114773924063375585731289764086179939986060839376505536511 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G015082P08LogY * q11EdgeS000G015082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G015082P08LogY) * q11EdgeS000G015082P08LogP6) / ((1 : Rat) - (q11EdgeS000G015082P08LogY ^ 2))))) + ((q11EdgeS000G015082P08LogK : Rat) * L2.lo))) = N3.frac (319466177881) 1099511627776 := root129_rdn_cert (319466177881 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1881614525341508113102268394327761322799548945099239916221852276865011226526978297449982031656893393322431393646179930548127615846420189060592911451684864000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((319466181312 : Int)-1) * 1881614525341508113102268394327761322799548945099239916221852276865011226526978297449982031656893393322431393646179930548127615846420189060592911451684864000000000000000000000 < (546708367537734057374714500924532953407976289903304384841220992086656468955064011021047389196721631109889733226813466436541639812898568605506124445153578474807295595874046027 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12215472158548547107241823942875729502913853950522731325421864384698949909370013129151170242757826155136416141516063125764399498175470042710924088348284539868216617915645951 rfl
  have hInt119 : (546708367537734057374714500924532953407976289903304384841220992086656468955064011021047389196721631109889733226813466436541639812898568605506124445153578474807295595874046027 : Int) * 1099511627776 ≤ (319466181312 : Int) * 1881614525341508113102268394327761322799548945099239916221852276865011226526978297449982031656893393322431393646179930548127615846420189060592911451684864000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1869399053182959565995026570384885593296635091148717184896430412480312276617608284320830861414135567167294977504663867422363216348244719017881987363336579460131783382084354048 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G015082P08LogY * q11EdgeS000G015082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G015082P08LogY) * q11EdgeS000G015082P08LogP6) / ((1 : Rat) - (q11EdgeS000G015082P08LogY ^ 2))))) + ((q11EdgeS000G015082P08LogUp - q11EdgeS000G015082P08LogDown) / q11EdgeS000G015082P08LogDown)) + ((q11EdgeS000G015082P08LogK : Rat) * L2.hi))) = N3.frac (319466181312) 1099511627776 := root129_rup_cert (319466181312 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G015082P08LogPositive.lo = N3.frac (319466177881) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G015082P08LogPositive.hi = N3.frac (4991659083) (17179869184) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (319466177881 : Int) * 1099511627776 = (319466177881 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G015082P08LogY * q11EdgeS000G015082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G015082P08LogY) * q11EdgeS000G015082P08LogP6) / ((1 : Rat) - (q11EdgeS000G015082P08LogY ^ 2))))) + ((q11EdgeS000G015082P08LogK : Rat) * L2.lo))) = q11EdgeS000G015082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (319466181312 : Int) * 17179869184 = (4991659083 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G015082P08LogY * q11EdgeS000G015082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G015082P08LogY) * q11EdgeS000G015082P08LogP6) / ((1 : Rat) - (q11EdgeS000G015082P08LogY ^ 2))))) + ((q11EdgeS000G015082P08LogUp - q11EdgeS000G015082P08LogDown) / q11EdgeS000G015082P08LogDown)) + ((q11EdgeS000G015082P08LogK : Rat) * L2.hi))) = q11EdgeS000G015082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G015082P08LogValue : QI := ⟨((319466177881 : Rat) / 1099511627776), ((4991659083 : Rat) / 17179869184)⟩
theorem q11EdgeS000G015082P08LogValue_exact : logI q11EdgeS000G015082P08LogArgument = q11EdgeS000G015082P08LogValue := by
  refine q11LogI082_exact q11EdgeS000G015082P08LogArgument q11EdgeS000G015082P08LogK q11EdgeS000G015082P08LogPositive q11EdgeS000G015082P08LogValue q11EdgeS000G015082P08LogK_exact q11EdgeS000G015082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082P08LogArgument = N3.frac (33438612492937873429611625393215989907352241) (25007067809707036093241710360074456025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25007067809707036093241710360074456025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25007067809707036093241710360074456024999999 rfl
  have hInt7 : (0 : Int) * 25007067809707036093241710360074456025000000 < (33438612492937873429611625393215989907352241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33438612492937873429611625393215989907352240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G015082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G015082P08LogPositive.lo = N3.frac (319466177881) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G015082P08LogPositive.hi = N3.frac (4991659083) (17179869184) := rfl
  have hBridge11 : q11EdgeS000G015082P08LogValue.lo = N3.frac (319466177881) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G015082P08LogValue.hi = N3.frac (4991659083) (17179869184) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (319466177881 : Int) * 1099511627776 = (319466177881 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G015082P08LogPositive.lo = q11EdgeS000G015082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4991659083 : Int) * 17179869184 = (4991659083 : Int) * 17179869184 := rfl
  have hBridge20 : q11EdgeS000G015082P08LogPositive.hi = q11EdgeS000G015082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G015082P08AtanMagnitude : Rat := ((5781010435220433787079 : Rat) / 136128030950000000000)
def q11EdgeS000G015082P08AtanReduced : Rat := ((136128030950000000000 : Rat) / 5781010435220433787079)
def q11EdgeS000G015082P08AtanRatio : Rat := ((136128030950000000000 : Rat) / 5781010435220433787079)
def q11EdgeS000G015082P08AtanDown : Rat := ((12945345331 : Rat) / 549755813888)
def q11EdgeS000G015082P08AtanUp : Rat := ((25890690663 : Rat) / 1099511627776)
def q11EdgeS000G015082P08AtanIndex : Nat := 0
theorem q11EdgeS000G015082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G015082P08AtanArgument = q11EdgeS000G015082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS000G015082P08AtanArgument = N3.frac (5781010435220433787079) (136128030950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (136128030950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136128030949999999999 rfl
  have hInt5 : (0 : Int) * 136128030950000000000 ≤ (5781010435220433787079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5781010435220433787079 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G015082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G015082P08AtanMagnitude = N3.frac (5781010435220433787079) (136128030950000000000) := rfl
  have hInt8 : (136128030950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (136128030950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5781010435220433787079 : Int) * 136128030950000000000 = (5781010435220433787079 : Int) * 136128030950000000000 := rfl
  have hBridge11 : q11EdgeS000G015082P08AtanArgument = q11EdgeS000G015082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G015082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS000G015082P08AtanMagnitude = q11EdgeS000G015082P08AtanReduced := by
  have hBridge1 : q11EdgeS000G015082P08AtanMagnitude = N3.frac (5781010435220433787079) (136128030950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (136128030950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136128030949999999999 rfl
  have hInt5 : (1 : Int) * 136128030950000000000 < (5781010435220433787079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5644882404270433787078 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G015082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (136128030950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5781010435220433787079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5781010435220433787079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 136128030950000000000 * (5781010435220433787079 : Int) = (136128030950000000000 : Int) * 1 * (5781010435220433787079 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G015082P08AtanMagnitude) = N3.frac (136128030950000000000) (5781010435220433787079) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G015082P08AtanReduced = N3.frac (136128030950000000000) (5781010435220433787079) := rfl
  have hInt14 : (5781010435220433787079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5781010435220433787079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (136128030950000000000 : Int) * 5781010435220433787079 = (136128030950000000000 : Int) * 5781010435220433787079 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G015082P08AtanMagnitude) = q11EdgeS000G015082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G015082P08AtanIndex_exact : atIdx q11EdgeS000G015082P08AtanReduced = q11EdgeS000G015082P08AtanIndex := by
  have hBridge1 : q11EdgeS000G015082P08AtanReduced = N3.frac (136128030950000000000) (5781010435220433787079) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5781010435220433787079 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5781010435220433787078 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (136128030950000000000 : Int) * 8 < (1 : Int) * 5781010435220433787079 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4691986187620433787078 rfl
  have hBridge13 : q11EdgeS000G015082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G015082P08AtanIndex]
theorem q11EdgeS000G015082P08AtanRatio_exact : (q11EdgeS000G015082P08AtanReduced - (q11EdgeS000G015082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS000G015082P08AtanReduced * ((q11EdgeS000G015082P08AtanIndex : Rat) / 4)) = q11EdgeS000G015082P08AtanRatio := by
  have hBridge1 : q11EdgeS000G015082P08AtanReduced = N3.frac (136128030950000000000) (5781010435220433787079) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G015082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G015082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G015082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G015082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5781010435220433787079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5781010435220433787079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((136128030950000000000 : Int) * 1 - (0 : Int) * 5781010435220433787079) * (5781010435220433787079 : Int) = (136128030950000000000 : Int) * 5781010435220433787079 * 1 := rfl
  have hBridge16 : (q11EdgeS000G015082P08AtanReduced - ((q11EdgeS000G015082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (136128030950000000000) (5781010435220433787079) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5781010435220433787079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (136128030950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5781010435220433787079 * 1 := rfl
  have hBridge22 : (q11EdgeS000G015082P08AtanReduced * ((q11EdgeS000G015082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G015082P08AtanReduced * ((q11EdgeS000G015082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5781010435220433787079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5781010435220433787079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (136128030950000000000 : Int) * 1 * (5781010435220433787079 : Int) = (136128030950000000000 : Int) * 5781010435220433787079 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G015082P08AtanReduced - ((q11EdgeS000G015082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G015082P08AtanReduced * ((q11EdgeS000G015082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (136128030950000000000) (5781010435220433787079) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G015082P08AtanRatio = N3.frac (136128030950000000000) (5781010435220433787079) := rfl
  have hInt35 : (5781010435220433787079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5781010435220433787079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (136128030950000000000 : Int) * 5781010435220433787079 = (136128030950000000000 : Int) * 5781010435220433787079 := rfl
  have hBridge38 : ((q11EdgeS000G015082P08AtanReduced - ((q11EdgeS000G015082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G015082P08AtanReduced * ((q11EdgeS000G015082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G015082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G015082P08AtanDown_exact : rdn q11EdgeS000G015082P08AtanRatio = q11EdgeS000G015082P08AtanDown := by
  have hBridge1 : q11EdgeS000G015082P08AtanRatio = N3.frac (136128030950000000000) (5781010435220433787079) := rfl
  have hInt2 : 0 < (5781010435220433787079 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (25890690662 : Int) * 5781010435220433787079 ≤ (136128030950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3689966704484438443702 rfl
  have hInt4 : (136128030950000000000 : Int) * 1099511627776 < ((25890690662 : Int)+1) * 5781010435220433787079 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2091043730735995343376 rfl
  have hBridge5 : (rdn q11EdgeS000G015082P08AtanRatio) = N3.frac (25890690662) 1099511627776 := root129_rdn_cert (25890690662 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G015082P08AtanDown = N3.frac (12945345331) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (25890690662 : Int) * 549755813888 = (12945345331 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G015082P08AtanRatio) = q11EdgeS000G015082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G015082P08AtanUp_exact : rup q11EdgeS000G015082P08AtanRatio = q11EdgeS000G015082P08AtanUp := by
  have hBridge1 : q11EdgeS000G015082P08AtanRatio = N3.frac (136128030950000000000) (5781010435220433787079) := rfl
  have hInt2 : 0 < (5781010435220433787079 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((25890690663 : Int)-1) * 5781010435220433787079 < (136128030950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3689966704484438443701 rfl
  have hInt4 : (136128030950000000000 : Int) * 1099511627776 ≤ (25890690663 : Int) * 5781010435220433787079 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2091043730735995343377 rfl
  have hBridge5 : (rup q11EdgeS000G015082P08AtanRatio) = N3.frac (25890690663) 1099511627776 := root129_rup_cert (25890690663 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G015082P08AtanUp = N3.frac (25890690663) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (25890690663 : Int) * 1099511627776 = (25890690663 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G015082P08AtanRatio) = q11EdgeS000G015082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G015082P08AtanH0 : Rat := ((8736174448348442612649497048666351173125553738910193647638730994846686743006356720963523325954055409830709407055918043437 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS000G015082P08AtanH1 : Rat := ((9633767910999555758768598871433939724733234675774122295738224427062255232641611364363977891455643 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS000G015082P08AtanH2 : Rat := ((19124066886362649661654522108281700349391554071001503320507042616338730717 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G015082P08AtanH3 : Rat := ((9039143212577315337665032007950069790941355967919 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G015082P08AtanH4 : Rat := ((3323037766248580638945935 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G015082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G015082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G015082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G015082P08AtanP1 : Rat := ((167581965738843499561 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G015082P08AtanP2 : Rat := ((28083715240894916513707751573545407192721 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G015082P08AtanP3 : Rat := ((4706324205319088917135486702869346154292411995173724405895481 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G015082P08AtanP4 : Rat := ((788695061731673418669884979110729101930484679530085992530191072806137802035383841 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G015082P08AtanP5 : Rat := ((132171068813512353735275528530178467251714387390613068820089057514583114105958417780263190834349993801 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G015082P08AtanP6 : Rat := ((22149487525572353813625778405377991016531404001833852484084566581588186771452522677951144891906502890592927833629496221361 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G015082P08AtanH6_exact : hsum (-q11EdgeS000G015082P08AtanDown ^ 2) 6 0 = q11EdgeS000G015082P08AtanH6 := by
  have hBridge1 : q11EdgeS000G015082P08AtanDown = N3.frac (12945345331) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12945345331 : Int) * (12945345331 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (167581965738843499561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G015082P08AtanDown * q11EdgeS000G015082P08AtanDown) = N3.frac (167581965738843499561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P08AtanDown ^ 2) = (q11EdgeS000G015082P08AtanDown * q11EdgeS000G015082P08AtanDown) := pow_two q11EdgeS000G015082P08AtanDown
  have hBridge8 : (q11EdgeS000G015082P08AtanDown ^ 2) = N3.frac (167581965738843499561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082P08AtanDown ^ 2)) = N3.frac (-167581965738843499561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (167581965738843499561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G015082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G015082P08AtanH5_exact : hsum (-q11EdgeS000G015082P08AtanDown ^ 2) 5 1 = q11EdgeS000G015082P08AtanH5 := by
  have hBridge1 : q11EdgeS000G015082P08AtanDown = N3.frac (12945345331) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12945345331 : Int) * (12945345331 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (167581965738843499561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G015082P08AtanDown * q11EdgeS000G015082P08AtanDown) = N3.frac (167581965738843499561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P08AtanDown ^ 2) = (q11EdgeS000G015082P08AtanDown * q11EdgeS000G015082P08AtanDown) := pow_two q11EdgeS000G015082P08AtanDown
  have hBridge8 : (q11EdgeS000G015082P08AtanDown ^ 2) = N3.frac (167581965738843499561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082P08AtanDown ^ 2)) = N3.frac (-167581965738843499561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (167581965738843499561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-167581965738843499561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G015082P08AtanDown ^ 2)) * q11EdgeS000G015082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G015082P08AtanDown ^ 2)) * q11EdgeS000G015082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G015082P08AtanDown ^ 2)) * q11EdgeS000G015082P08AtanH6)) = q11EdgeS000G015082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082P08AtanDown ^ 2) 5 0 q11EdgeS000G015082P08AtanH6 q11EdgeS000G015082P08AtanH5 q11EdgeS000G015082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a388cfa50c694d6c : q11EdgeS000G015082P08AtanH4 = N3.frac (3323037766248580638945935) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G015082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P08AtanH4_exact : hsum (-q11EdgeS000G015082P08AtanDown ^ 2) 4 2 = q11EdgeS000G015082P08AtanH4 := by
  have hBridge1 : q11EdgeS000G015082P08AtanDown = N3.frac (12945345331) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12945345331 : Int) * (12945345331 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (167581965738843499561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G015082P08AtanDown * q11EdgeS000G015082P08AtanDown) = N3.frac (167581965738843499561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P08AtanDown ^ 2) = (q11EdgeS000G015082P08AtanDown * q11EdgeS000G015082P08AtanDown) := pow_two q11EdgeS000G015082P08AtanDown
  have hBridge8 : (q11EdgeS000G015082P08AtanDown ^ 2) = N3.frac (167581965738843499561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082P08AtanDown ^ 2)) = N3.frac (-167581965738843499561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (167581965738843499561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082P08AtanH4 = N3.frac (3323037766248580638945935) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a388cfa50c694d6c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-167581965738843499561 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-167581965738843499561 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G015082P08AtanDown ^ 2)) * q11EdgeS000G015082P08AtanH5) = N3.frac (-167581965738843499561) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-167581965738843499561 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3323037766248580638945935 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G015082P08AtanDown ^ 2)) * q11EdgeS000G015082P08AtanH5)) = N3.frac (3323037766248580638945935) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3323037766248580638945935 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3323037766248580638945935 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G015082P08AtanDown ^ 2)) * q11EdgeS000G015082P08AtanH5)) = q11EdgeS000G015082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082P08AtanDown ^ 2) 4 1 q11EdgeS000G015082P08AtanH5 q11EdgeS000G015082P08AtanH4 q11EdgeS000G015082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8bf73417bc0431fd : q11EdgeS000G015082P08AtanH3 = N3.frac (9039143212577315337665032007950069790941355967919) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G015082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P08AtanH3_exact : hsum (-q11EdgeS000G015082P08AtanDown ^ 2) 3 3 = q11EdgeS000G015082P08AtanH3 := by
  have hBridge1 : q11EdgeS000G015082P08AtanDown = N3.frac (12945345331) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12945345331 : Int) * (12945345331 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (167581965738843499561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G015082P08AtanDown * q11EdgeS000G015082P08AtanDown) = N3.frac (167581965738843499561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P08AtanDown ^ 2) = (q11EdgeS000G015082P08AtanDown * q11EdgeS000G015082P08AtanDown) := pow_two q11EdgeS000G015082P08AtanDown
  have hBridge8 : (q11EdgeS000G015082P08AtanDown ^ 2) = N3.frac (167581965738843499561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082P08AtanDown ^ 2)) = N3.frac (-167581965738843499561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (167581965738843499561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082P08AtanH3 = N3.frac (9039143212577315337665032007950069790941355967919) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8bf73417bc0431fd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082P08AtanH4 = N3.frac (3323037766248580638945935) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a388cfa50c694d6c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-167581965738843499561 : Int) * (3323037766248580638945935 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-556881201092352674323984925990199025675234535 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G015082P08AtanDown ^ 2)) * q11EdgeS000G015082P08AtanH4) = N3.frac (-556881201092352674323984925990199025675234535) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-556881201092352674323984925990199025675234535 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9039143212577315337665032007950069790941355967919 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G015082P08AtanDown ^ 2)) * q11EdgeS000G015082P08AtanH4)) = N3.frac (9039143212577315337665032007950069790941355967919) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9039143212577315337665032007950069790941355967919 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9039143212577315337665032007950069790941355967919 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G015082P08AtanDown ^ 2)) * q11EdgeS000G015082P08AtanH4)) = q11EdgeS000G015082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082P08AtanDown ^ 2) 3 2 q11EdgeS000G015082P08AtanH4 q11EdgeS000G015082P08AtanH3 q11EdgeS000G015082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3bb0f25862307bd2 : q11EdgeS000G015082P08AtanH2 = N3.frac (19124066886362649661654522108281700349391554071001503320507042616338730717) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G015082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P08AtanH2_exact : hsum (-q11EdgeS000G015082P08AtanDown ^ 2) 2 4 = q11EdgeS000G015082P08AtanH2 := by
  have hBridge1 : q11EdgeS000G015082P08AtanDown = N3.frac (12945345331) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12945345331 : Int) * (12945345331 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (167581965738843499561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G015082P08AtanDown * q11EdgeS000G015082P08AtanDown) = N3.frac (167581965738843499561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P08AtanDown ^ 2) = (q11EdgeS000G015082P08AtanDown * q11EdgeS000G015082P08AtanDown) := pow_two q11EdgeS000G015082P08AtanDown
  have hBridge8 : (q11EdgeS000G015082P08AtanDown ^ 2) = N3.frac (167581965738843499561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082P08AtanDown ^ 2)) = N3.frac (-167581965738843499561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (167581965738843499561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082P08AtanH2 = N3.frac (19124066886362649661654522108281700349391554071001503320507042616338730717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3bb0f25862307bd2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082P08AtanH3 = N3.frac (9039143212577315337665032007950069790941355967919) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8bf73417bc0431fd
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-167581965738843499561 : Int) * (9039143212577315337665032007950069790941355967919 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-1514797388158631422924228390042840960583999970961642080694906406583559 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G015082P08AtanDown ^ 2)) * q11EdgeS000G015082P08AtanH3) = N3.frac (-1514797388158631422924228390042840960583999970961642080694906406583559) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-1514797388158631422924228390042840960583999970961642080694906406583559 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19124066886362649661654522108281700349391554071001503320507042616338730717 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G015082P08AtanDown ^ 2)) * q11EdgeS000G015082P08AtanH3)) = N3.frac (19124066886362649661654522108281700349391554071001503320507042616338730717) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19124066886362649661654522108281700349391554071001503320507042616338730717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19124066886362649661654522108281700349391554071001503320507042616338730717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G015082P08AtanDown ^ 2)) * q11EdgeS000G015082P08AtanH3)) = q11EdgeS000G015082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082P08AtanDown ^ 2) 2 3 q11EdgeS000G015082P08AtanH3 q11EdgeS000G015082P08AtanH2 q11EdgeS000G015082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_955c4d5ac79c87c5 : q11EdgeS000G015082P08AtanH1 = N3.frac (9633767910999555758768598871433939724733234675774122295738224427062255232641611364363977891455643) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G015082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P08AtanH1_exact : hsum (-q11EdgeS000G015082P08AtanDown ^ 2) 1 5 = q11EdgeS000G015082P08AtanH1 := by
  have hBridge1 : q11EdgeS000G015082P08AtanDown = N3.frac (12945345331) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12945345331 : Int) * (12945345331 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (167581965738843499561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G015082P08AtanDown * q11EdgeS000G015082P08AtanDown) = N3.frac (167581965738843499561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P08AtanDown ^ 2) = (q11EdgeS000G015082P08AtanDown * q11EdgeS000G015082P08AtanDown) := pow_two q11EdgeS000G015082P08AtanDown
  have hBridge8 : (q11EdgeS000G015082P08AtanDown ^ 2) = N3.frac (167581965738843499561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082P08AtanDown ^ 2)) = N3.frac (-167581965738843499561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (167581965738843499561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082P08AtanH1 = N3.frac (9633767910999555758768598871433939724733234675774122295738224427062255232641611364363977891455643) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_955c4d5ac79c87c5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082P08AtanH2 = N3.frac (19124066886362649661654522108281700349391554071001503320507042616338730717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3bb0f25862307bd2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-167581965738843499561 : Int) * (19124066886362649661654522108281700349391554071001503320507042616338730717 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-3204848721737777037065466948219229821936118452182193671279701979400170782762992184933086715237 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G015082P08AtanDown ^ 2)) * q11EdgeS000G015082P08AtanH2) = N3.frac (-3204848721737777037065466948219229821936118452182193671279701979400170782762992184933086715237) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-3204848721737777037065466948219229821936118452182193671279701979400170782762992184933086715237 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9633767910999555758768598871433939724733234675774122295738224427062255232641611364363977891455643 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G015082P08AtanDown ^ 2)) * q11EdgeS000G015082P08AtanH2)) = N3.frac (9633767910999555758768598871433939724733234675774122295738224427062255232641611364363977891455643) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9633767910999555758768598871433939724733234675774122295738224427062255232641611364363977891455643 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9633767910999555758768598871433939724733234675774122295738224427062255232641611364363977891455643 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G015082P08AtanDown ^ 2)) * q11EdgeS000G015082P08AtanH2)) = q11EdgeS000G015082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082P08AtanDown ^ 2) 1 4 q11EdgeS000G015082P08AtanH2 q11EdgeS000G015082P08AtanH1 q11EdgeS000G015082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ad8d2bcd67e157da : q11EdgeS000G015082P08AtanH0 = N3.frac (8736174448348442612649497048666351173125553738910193647638730994846686743006356720963523325954055409830709407055918043437) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G015082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P08AtanH0_exact : hsum (-q11EdgeS000G015082P08AtanDown ^ 2) 0 6 = q11EdgeS000G015082P08AtanH0 := by
  have hBridge1 : q11EdgeS000G015082P08AtanDown = N3.frac (12945345331) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12945345331 : Int) * (12945345331 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (167581965738843499561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G015082P08AtanDown * q11EdgeS000G015082P08AtanDown) = N3.frac (167581965738843499561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P08AtanDown ^ 2) = (q11EdgeS000G015082P08AtanDown * q11EdgeS000G015082P08AtanDown) := pow_two q11EdgeS000G015082P08AtanDown
  have hBridge8 : (q11EdgeS000G015082P08AtanDown ^ 2) = N3.frac (167581965738843499561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082P08AtanDown ^ 2)) = N3.frac (-167581965738843499561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (167581965738843499561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082P08AtanH0 = N3.frac (8736174448348442612649497048666351173125553738910193647638730994846686743006356720963523325954055409830709407055918043437) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ad8d2bcd67e157da
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082P08AtanH1 = N3.frac (9633767910999555758768598871433939724733234675774122295738224427062255232641611364363977891455643) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_955c4d5ac79c87c5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-167581965738843499561 : Int) * (9633767910999555758768598871433939724733234675774122295738224427062255232641611364363977891455643 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-1614445763997097465502883941496624288929241708223805445482550478844517040864704223704358729223482674568416074521472723 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G015082P08AtanDown ^ 2)) * q11EdgeS000G015082P08AtanH1) = N3.frac (-1614445763997097465502883941496624288929241708223805445482550478844517040864704223704358729223482674568416074521472723) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-1614445763997097465502883941496624288929241708223805445482550478844517040864704223704358729223482674568416074521472723 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8736174448348442612649497048666351173125553738910193647638730994846686743006356720963523325954055409830709407055918043437 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G015082P08AtanDown ^ 2)) * q11EdgeS000G015082P08AtanH1)) = N3.frac (8736174448348442612649497048666351173125553738910193647638730994846686743006356720963523325954055409830709407055918043437) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8736174448348442612649497048666351173125553738910193647638730994846686743006356720963523325954055409830709407055918043437 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8736174448348442612649497048666351173125553738910193647638730994846686743006356720963523325954055409830709407055918043437 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G015082P08AtanDown ^ 2)) * q11EdgeS000G015082P08AtanH1)) = q11EdgeS000G015082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082P08AtanDown ^ 2) 0 5 q11EdgeS000G015082P08AtanH1 q11EdgeS000G015082P08AtanH0 q11EdgeS000G015082P08AtanH1_exact hBridge33
theorem q11EdgeS000G015082P08AtanP0_exact : (q11EdgeS000G015082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G015082P08AtanP0 := by
  have hBridge1 : q11EdgeS000G015082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G015082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_12d5c6d6110be9eb : q11EdgeS000G015082P08AtanP1 = N3.frac (167581965738843499561) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G015082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P08AtanP1_exact : (q11EdgeS000G015082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G015082P08AtanP1 := by
  have hBridge1 : q11EdgeS000G015082P08AtanP1 = N3.frac (167581965738843499561) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_12d5c6d6110be9eb
  have hBridge2 : q11EdgeS000G015082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G015082P08AtanDown = N3.frac (12945345331) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12945345331 : Int) * (12945345331 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (167581965738843499561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G015082P08AtanDown * q11EdgeS000G015082P08AtanDown) = N3.frac (167581965738843499561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P08AtanDown ^ 2) = (q11EdgeS000G015082P08AtanDown * q11EdgeS000G015082P08AtanDown) := pow_two q11EdgeS000G015082P08AtanDown
  have hBridge10 : (q11EdgeS000G015082P08AtanDown ^ 2) = N3.frac (167581965738843499561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (167581965738843499561 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (167581965738843499561 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082P08AtanP0 * (q11EdgeS000G015082P08AtanDown ^ 2)) = N3.frac (167581965738843499561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (167581965738843499561 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (167581965738843499561 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082P08AtanP0 * (q11EdgeS000G015082P08AtanDown ^ 2)) = q11EdgeS000G015082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P08AtanDown ^ 2) 0 q11EdgeS000G015082P08AtanP0 q11EdgeS000G015082P08AtanP1 q11EdgeS000G015082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f89109c45d676c8f : q11EdgeS000G015082P08AtanP2 = N3.frac (28083715240894916513707751573545407192721) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G015082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P08AtanP2_exact : (q11EdgeS000G015082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G015082P08AtanP2 := by
  have hBridge1 : q11EdgeS000G015082P08AtanP2 = N3.frac (28083715240894916513707751573545407192721) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f89109c45d676c8f
  have hBridge2 : q11EdgeS000G015082P08AtanP1 = N3.frac (167581965738843499561) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_12d5c6d6110be9eb
  have hBridge3 : q11EdgeS000G015082P08AtanDown = N3.frac (12945345331) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12945345331 : Int) * (12945345331 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (167581965738843499561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G015082P08AtanDown * q11EdgeS000G015082P08AtanDown) = N3.frac (167581965738843499561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P08AtanDown ^ 2) = (q11EdgeS000G015082P08AtanDown * q11EdgeS000G015082P08AtanDown) := pow_two q11EdgeS000G015082P08AtanDown
  have hBridge10 : (q11EdgeS000G015082P08AtanDown ^ 2) = N3.frac (167581965738843499561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (167581965738843499561 : Int) * (167581965738843499561 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (28083715240894916513707751573545407192721 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082P08AtanP1 * (q11EdgeS000G015082P08AtanDown ^ 2)) = N3.frac (28083715240894916513707751573545407192721) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28083715240894916513707751573545407192721 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (28083715240894916513707751573545407192721 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082P08AtanP1 * (q11EdgeS000G015082P08AtanDown ^ 2)) = q11EdgeS000G015082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P08AtanDown ^ 2) 1 q11EdgeS000G015082P08AtanP1 q11EdgeS000G015082P08AtanP2 q11EdgeS000G015082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_32b6555deb583c68 : q11EdgeS000G015082P08AtanP3 = N3.frac (4706324205319088917135486702869346154292411995173724405895481) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G015082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P08AtanP3_exact : (q11EdgeS000G015082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G015082P08AtanP3 := by
  have hBridge1 : q11EdgeS000G015082P08AtanP3 = N3.frac (4706324205319088917135486702869346154292411995173724405895481) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_32b6555deb583c68
  have hBridge2 : q11EdgeS000G015082P08AtanP2 = N3.frac (28083715240894916513707751573545407192721) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f89109c45d676c8f
  have hBridge3 : q11EdgeS000G015082P08AtanDown = N3.frac (12945345331) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12945345331 : Int) * (12945345331 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (167581965738843499561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G015082P08AtanDown * q11EdgeS000G015082P08AtanDown) = N3.frac (167581965738843499561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P08AtanDown ^ 2) = (q11EdgeS000G015082P08AtanDown * q11EdgeS000G015082P08AtanDown) := pow_two q11EdgeS000G015082P08AtanDown
  have hBridge10 : (q11EdgeS000G015082P08AtanDown ^ 2) = N3.frac (167581965738843499561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (28083715240894916513707751573545407192721 : Int) * (167581965738843499561 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (4706324205319088917135486702869346154292411995173724405895481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082P08AtanP2 * (q11EdgeS000G015082P08AtanDown ^ 2)) = N3.frac (4706324205319088917135486702869346154292411995173724405895481) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4706324205319088917135486702869346154292411995173724405895481 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (4706324205319088917135486702869346154292411995173724405895481 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082P08AtanP2 * (q11EdgeS000G015082P08AtanDown ^ 2)) = q11EdgeS000G015082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P08AtanDown ^ 2) 2 q11EdgeS000G015082P08AtanP2 q11EdgeS000G015082P08AtanP3 q11EdgeS000G015082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4a61273a0a8bf313 : q11EdgeS000G015082P08AtanP4 = N3.frac (788695061731673418669884979110729101930484679530085992530191072806137802035383841) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G015082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P08AtanP4_exact : (q11EdgeS000G015082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G015082P08AtanP4 := by
  have hBridge1 : q11EdgeS000G015082P08AtanP4 = N3.frac (788695061731673418669884979110729101930484679530085992530191072806137802035383841) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4a61273a0a8bf313
  have hBridge2 : q11EdgeS000G015082P08AtanP3 = N3.frac (4706324205319088917135486702869346154292411995173724405895481) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_32b6555deb583c68
  have hBridge3 : q11EdgeS000G015082P08AtanDown = N3.frac (12945345331) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12945345331 : Int) * (12945345331 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (167581965738843499561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G015082P08AtanDown * q11EdgeS000G015082P08AtanDown) = N3.frac (167581965738843499561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P08AtanDown ^ 2) = (q11EdgeS000G015082P08AtanDown * q11EdgeS000G015082P08AtanDown) := pow_two q11EdgeS000G015082P08AtanDown
  have hBridge10 : (q11EdgeS000G015082P08AtanDown ^ 2) = N3.frac (167581965738843499561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4706324205319088917135486702869346154292411995173724405895481 : Int) * (167581965738843499561 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (788695061731673418669884979110729101930484679530085992530191072806137802035383841 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082P08AtanP3 * (q11EdgeS000G015082P08AtanDown ^ 2)) = N3.frac (788695061731673418669884979110729101930484679530085992530191072806137802035383841) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (788695061731673418669884979110729101930484679530085992530191072806137802035383841 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (788695061731673418669884979110729101930484679530085992530191072806137802035383841 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082P08AtanP3 * (q11EdgeS000G015082P08AtanDown ^ 2)) = q11EdgeS000G015082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P08AtanDown ^ 2) 3 q11EdgeS000G015082P08AtanP3 q11EdgeS000G015082P08AtanP4 q11EdgeS000G015082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_49fd3047e8c4c603 : q11EdgeS000G015082P08AtanP5 = N3.frac (132171068813512353735275528530178467251714387390613068820089057514583114105958417780263190834349993801) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G015082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P08AtanP5_exact : (q11EdgeS000G015082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G015082P08AtanP5 := by
  have hBridge1 : q11EdgeS000G015082P08AtanP5 = N3.frac (132171068813512353735275528530178467251714387390613068820089057514583114105958417780263190834349993801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_49fd3047e8c4c603
  have hBridge2 : q11EdgeS000G015082P08AtanP4 = N3.frac (788695061731673418669884979110729101930484679530085992530191072806137802035383841) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4a61273a0a8bf313
  have hBridge3 : q11EdgeS000G015082P08AtanDown = N3.frac (12945345331) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12945345331 : Int) * (12945345331 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (167581965738843499561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G015082P08AtanDown * q11EdgeS000G015082P08AtanDown) = N3.frac (167581965738843499561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P08AtanDown ^ 2) = (q11EdgeS000G015082P08AtanDown * q11EdgeS000G015082P08AtanDown) := pow_two q11EdgeS000G015082P08AtanDown
  have hBridge10 : (q11EdgeS000G015082P08AtanDown ^ 2) = N3.frac (167581965738843499561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (788695061731673418669884979110729101930484679530085992530191072806137802035383841 : Int) * (167581965738843499561 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (132171068813512353735275528530178467251714387390613068820089057514583114105958417780263190834349993801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082P08AtanP4 * (q11EdgeS000G015082P08AtanDown ^ 2)) = N3.frac (132171068813512353735275528530178467251714387390613068820089057514583114105958417780263190834349993801) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (132171068813512353735275528530178467251714387390613068820089057514583114105958417780263190834349993801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (132171068813512353735275528530178467251714387390613068820089057514583114105958417780263190834349993801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082P08AtanP4 * (q11EdgeS000G015082P08AtanDown ^ 2)) = q11EdgeS000G015082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P08AtanDown ^ 2) 4 q11EdgeS000G015082P08AtanP4 q11EdgeS000G015082P08AtanP5 q11EdgeS000G015082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_954f6459946d2a8c : q11EdgeS000G015082P08AtanP6 = N3.frac (22149487525572353813625778405377991016531404001833852484084566581588186771452522677951144891906502890592927833629496221361) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G015082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P08AtanP6_exact : (q11EdgeS000G015082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G015082P08AtanP6 := by
  have hBridge1 : q11EdgeS000G015082P08AtanP6 = N3.frac (22149487525572353813625778405377991016531404001833852484084566581588186771452522677951144891906502890592927833629496221361) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_954f6459946d2a8c
  have hBridge2 : q11EdgeS000G015082P08AtanP5 = N3.frac (132171068813512353735275528530178467251714387390613068820089057514583114105958417780263190834349993801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_49fd3047e8c4c603
  have hBridge3 : q11EdgeS000G015082P08AtanDown = N3.frac (12945345331) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12945345331 : Int) * (12945345331 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (167581965738843499561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G015082P08AtanDown * q11EdgeS000G015082P08AtanDown) = N3.frac (167581965738843499561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P08AtanDown ^ 2) = (q11EdgeS000G015082P08AtanDown * q11EdgeS000G015082P08AtanDown) := pow_two q11EdgeS000G015082P08AtanDown
  have hBridge10 : (q11EdgeS000G015082P08AtanDown ^ 2) = N3.frac (167581965738843499561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (132171068813512353735275528530178467251714387390613068820089057514583114105958417780263190834349993801 : Int) * (167581965738843499561 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (22149487525572353813625778405377991016531404001833852484084566581588186771452522677951144891906502890592927833629496221361 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082P08AtanP5 * (q11EdgeS000G015082P08AtanDown ^ 2)) = N3.frac (22149487525572353813625778405377991016531404001833852484084566581588186771452522677951144891906502890592927833629496221361) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22149487525572353813625778405377991016531404001833852484084566581588186771452522677951144891906502890592927833629496221361 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (22149487525572353813625778405377991016531404001833852484084566581588186771452522677951144891906502890592927833629496221361 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082P08AtanP5 * (q11EdgeS000G015082P08AtanDown ^ 2)) = q11EdgeS000G015082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P08AtanDown ^ 2) 5 q11EdgeS000G015082P08AtanP5 q11EdgeS000G015082P08AtanP6 q11EdgeS000G015082P08AtanP5_exact hBridge19
def q11EdgeS000G015082P08AtanSeries : QI := ⟨((444342600051033999351262938770834809542272341228515695620334909790352364743825770585413971443978961805271576178929367120536170946932775281593097316648959269 : Rat) / (45045 * 2 ^ 507)), ((444342600068199424578956035657751689681307496629401419350834801010802051563905914127737152346578963737793921464209293493934797279675058678740806494746493659 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G015082P08AtanShifted : QI := ⟨((444342600051033999351262938770834809542272341228515695620334909790352364743825770585413971443978961805271576178929367120536170946932775281593097316648959269 : Rat) / (45045 * 2 ^ 507)), ((444342600068199424578956035657751689681307496629401419350834801010802051563905914127737152346578963737793921464209293493934797279675058678740806494746493659 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G015082P08AtanPositive : QI := ⟨((556988044974541409412125469360541502670066194633549968237791568319895704379892581962800568784890686915686653438816884371779605837035789936873474533803570458310331292288721 : Rat) / (859165191650390625 * 2 ^ 507)), ((556988044974868813917322250901294546319382436823582721498784057589865949608147587870524815818818434331998702582091667547039579522722261631290631356458438683584527868524847 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS000G015082P08AtanValue : QI := ⟨((1701222919233 : Rat) / 1099511627776), ((1701222919235 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f75b538291b55e11 : q11EdgeS000G015082P08AtanSeries.lo = N3.frac (444342600051033999351262938770834809542272341228515695620334909790352364743825770585413971443978961805271576178929367120536170946932775281593097316648959269) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G015082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8fc64b511349d847 : q11EdgeS000G015082P08AtanSeries.hi = N3.frac (444342600068199424578956035657751689681307496629401419350834801010802051563905914127737152346578963737793921464209293493934797279675058678740806494746493659) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G015082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P08AtanSeries_exact : atser q11EdgeS000G015082P08AtanRatio = q11EdgeS000G015082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G015082P08AtanRatio q11EdgeS000G015082P08AtanDown q11EdgeS000G015082P08AtanUp q11EdgeS000G015082P08AtanH0 q11EdgeS000G015082P08AtanP6 q11EdgeS000G015082P08AtanSeries
    q11EdgeS000G015082P08AtanDown_exact q11EdgeS000G015082P08AtanUp_exact q11EdgeS000G015082P08AtanH0_exact q11EdgeS000G015082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082P08AtanDown = N3.frac (12945345331) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G015082P08AtanUp = N3.frac (25890690663) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G015082P08AtanH0 = N3.frac (8736174448348442612649497048666351173125553738910193647638730994846686743006356720963523325954055409830709407055918043437) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ad8d2bcd67e157da
  have hBridge7 : q11EdgeS000G015082P08AtanP6 = N3.frac (22149487525572353813625778405377991016531404001833852484084566581588186771452522677951144891906502890592927833629496221361) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_954f6459946d2a8c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (12945345331 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12945345331 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G015082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (12945345331 : Int) * (8736174448348442612649497048666351173125553738910193647638730994846686743006356720963523325954055409830709407055918043437 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (113092795105729012236783608158451228935827259770790668364765905458903541289396936881045616508948922320167265523049107099525823142647 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G015082P08AtanDown * q11EdgeS000G015082P08AtanH0) = N3.frac (113092795105729012236783608158451228935827259770790668364765905458903541289396936881045616508948922320167265523049107099525823142647) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (12945345331 : Int) * (22149487525572353813625778405377991016531404001833852484084566581588186771452522677951144891906502890592927833629496221361 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (286732764923210813543900514661300601296014754610014577692586895806121264186578878537186470172546346883275162152695543693077763815491 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G015082P08AtanDown * q11EdgeS000G015082P08AtanP6) = N3.frac (286732764923210813543900514661300601296014754610014577692586895806121264186578878537186470172546346883275162152695543693077763815491) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (286732764923210813543900514661300601296014754610014577692586895806121264186578878537186470172546346883275162152695543693077763815491 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (286732764923210813543900514661300601296014754610014577692586895806121264186578878537186470172546346883275162152695543693077763815491 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G015082P08AtanDown * q11EdgeS000G015082P08AtanP6) / (13 : Rat)) = N3.frac (286732764923210813543900514661300601296014754610014577692586895806121264186578878537186470172546346883275162152695543693077763815491) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((113092795105729012236783608158451228935827259770790668364765905458903541289396936881045616508948922320167265523049107099525823142647 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (286732764923210813543900514661300601296014754610014577692586895806121264186578878537186470172546346883275162152695543693077763815491 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (444342600051033999351262938770834809542272341228515695620334909790352364743825770585413971443978961805271576178929367120536170946932775281593097316648959269 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G015082P08AtanDown * q11EdgeS000G015082P08AtanH0) - ((q11EdgeS000G015082P08AtanDown * q11EdgeS000G015082P08AtanP6) / (13 : Rat))) = N3.frac (444342600051033999351262938770834809542272341228515695620334909790352364743825770585413971443978961805271576178929367120536170946932775281593097316648959269) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((113092795105729012236783608158451228935827259770790668364765905458903541289396936881045616508948922320167265523049107099525823142647 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (286732764923210813543900514661300601296014754610014577692586895806121264186578878537186470172546346883275162152695543693077763815491 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (444342600051033999353249996831752660480131571795118508787316292039799765767235397773350391804791953433534278417225113304437267820650955399386126219890311899 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G015082P08AtanDown * q11EdgeS000G015082P08AtanH0) + ((q11EdgeS000G015082P08AtanDown * q11EdgeS000G015082P08AtanP6) / (13 : Rat))) = N3.frac (444342600051033999353249996831752660480131571795118508787316292039799765767235397773350391804791953433534278417225113304437267820650955399386126219890311899) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((25890690663 : Int) * 549755813888 - (12945345331 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G015082P08AtanUp - q11EdgeS000G015082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((444342600051033999353249996831752660480131571795118508787316292039799765767235397773350391804791953433534278417225113304437267820650955399386126219890311899 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (444342600068199424578956035657751689681307496629401419350834801010802051563905914127737152346578963737793921464209293493934797279675058678740806494746493659 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G015082P08AtanDown * q11EdgeS000G015082P08AtanH0) + ((q11EdgeS000G015082P08AtanDown * q11EdgeS000G015082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G015082P08AtanUp - q11EdgeS000G015082P08AtanDown)) = N3.frac (444342600068199424578956035657751689681307496629401419350834801010802051563905914127737152346578963737793921464209293493934797279675058678740806494746493659) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G015082P08AtanSeries.lo = N3.frac (444342600051033999351262938770834809542272341228515695620334909790352364743825770585413971443978961805271576178929367120536170946932775281593097316648959269) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f75b538291b55e11
  have hBridge52 : q11EdgeS000G015082P08AtanSeries.hi = N3.frac (444342600068199424578956035657751689681307496629401419350834801010802051563905914127737152346578963737793921464209293493934797279675058678740806494746493659) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8fc64b511349d847
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (444342600051033999351262938770834809542272341228515695620334909790352364743825770585413971443978961805271576178929367120536170946932775281593097316648959269 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (444342600051033999351262938770834809542272341228515695620334909790352364743825770585413971443978961805271576178929367120536170946932775281593097316648959269 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G015082P08AtanDown * q11EdgeS000G015082P08AtanH0) - ((q11EdgeS000G015082P08AtanDown * q11EdgeS000G015082P08AtanP6) / (13 : Rat))) = q11EdgeS000G015082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (444342600068199424578956035657751689681307496629401419350834801010802051563905914127737152346578963737793921464209293493934797279675058678740806494746493659 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (444342600068199424578956035657751689681307496629401419350834801010802051563905914127737152346578963737793921464209293493934797279675058678740806494746493659 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G015082P08AtanDown * q11EdgeS000G015082P08AtanH0) + ((q11EdgeS000G015082P08AtanDown * q11EdgeS000G015082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G015082P08AtanUp - q11EdgeS000G015082P08AtanDown)) = q11EdgeS000G015082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9bb129ea515be5f5 : q11EdgeS000G015082P08AtanShifted.lo = N3.frac (444342600051033999351262938770834809542272341228515695620334909790352364743825770585413971443978961805271576178929367120536170946932775281593097316648959269) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G015082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5de88dd5b5af6a65 : q11EdgeS000G015082P08AtanShifted.hi = N3.frac (444342600068199424578956035657751689681307496629401419350834801010802051563905914127737152346578963737793921464209293493934797279675058678740806494746493659) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G015082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P08AtanShifted_exact : atanS q11EdgeS000G015082P08AtanReduced = q11EdgeS000G015082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G015082P08AtanReduced q11EdgeS000G015082P08AtanRatio q11EdgeS000G015082P08AtanIndex q11EdgeS000G015082P08AtanSeries q11EdgeS000G015082P08AtanShifted
    q11EdgeS000G015082P08AtanIndex_exact q11EdgeS000G015082P08AtanRatio_exact q11EdgeS000G015082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082P08AtanSeries.lo = N3.frac (444342600051033999351262938770834809542272341228515695620334909790352364743825770585413971443978961805271576178929367120536170946932775281593097316648959269) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f75b538291b55e11
  have hBridge5 : q11EdgeS000G015082P08AtanSeries.hi = N3.frac (444342600068199424578956035657751689681307496629401419350834801010802051563905914127737152346578963737793921464209293493934797279675058678740806494746493659) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8fc64b511349d847
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (444342600051033999351262938770834809542272341228515695620334909790352364743825770585413971443978961805271576178929367120536170946932775281593097316648959269 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (444342600051033999351262938770834809542272341228515695620334909790352364743825770585413971443978961805271576178929367120536170946932775281593097316648959269 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G015082P08AtanSeries.lo) = N3.frac (444342600051033999351262938770834809542272341228515695620334909790352364743825770585413971443978961805271576178929367120536170946932775281593097316648959269) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (444342600068199424578956035657751689681307496629401419350834801010802051563905914127737152346578963737793921464209293493934797279675058678740806494746493659 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (444342600068199424578956035657751689681307496629401419350834801010802051563905914127737152346578963737793921464209293493934797279675058678740806494746493659 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G015082P08AtanSeries.hi) = N3.frac (444342600068199424578956035657751689681307496629401419350834801010802051563905914127737152346578963737793921464209293493934797279675058678740806494746493659) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G015082P08AtanShifted.lo = N3.frac (444342600051033999351262938770834809542272341228515695620334909790352364743825770585413971443978961805271576178929367120536170946932775281593097316648959269) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9bb129ea515be5f5
  have hBridge17 : q11EdgeS000G015082P08AtanShifted.hi = N3.frac (444342600068199424578956035657751689681307496629401419350834801010802051563905914127737152346578963737793921464209293493934797279675058678740806494746493659) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5de88dd5b5af6a65
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (444342600051033999351262938770834809542272341228515695620334909790352364743825770585413971443978961805271576178929367120536170946932775281593097316648959269 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (444342600051033999351262938770834809542272341228515695620334909790352364743825770585413971443978961805271576178929367120536170946932775281593097316648959269 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G015082P08AtanSeries.lo) = q11EdgeS000G015082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (444342600068199424578956035657751689681307496629401419350834801010802051563905914127737152346578963737793921464209293493934797279675058678740806494746493659 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (444342600068199424578956035657751689681307496629401419350834801010802051563905914127737152346578963737793921464209293493934797279675058678740806494746493659 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G015082P08AtanSeries.hi) = q11EdgeS000G015082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G015082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b06b18426ff6ce7b : q11EdgeS000G015082P08AtanPositive.lo = N3.frac (556988044974541409412125469360541502670066194633549968237791568319895704379892581962800568784890686915686653438816884371779605837035789936873474533803570458310331292288721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G015082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_143752e0fce396d0 : q11EdgeS000G015082P08AtanPositive.hi = N3.frac (556988044974868813917322250901294546319382436823582721498784057589865949608147587870524815818818434331998702582091667547039579522722261631290631356458438683584527868524847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G015082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P08AtanPositive_exact : atanP q11EdgeS000G015082P08AtanMagnitude = q11EdgeS000G015082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G015082P08AtanMagnitude q11EdgeS000G015082P08AtanReduced q11EdgeS000G015082P08AtanShifted q11EdgeS000G015082P08AtanPositive
    q11EdgeS000G015082P08AtanReduced_exact q11EdgeS000G015082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082P08AtanMagnitude = N3.frac (5781010435220433787079) (136128030950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (136128030950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136128030949999999999 rfl
  have hInt7 : (1 : Int) * 136128030950000000000 < (5781010435220433787079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5644882404270433787078 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G015082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G015082P08AtanShifted.lo = N3.frac (444342600051033999351262938770834809542272341228515695620334909790352364743825770585413971443978961805271576178929367120536170946932775281593097316648959269) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9bb129ea515be5f5
  have hBridge24 : q11EdgeS000G015082P08AtanShifted.hi = N3.frac (444342600068199424578956035657751689681307496629401419350834801010802051563905914127737152346578963737793921464209293493934797279675058678740806494746493659) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5de88dd5b5af6a65
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (444342600068199424578956035657751689681307496629401419350834801010802051563905914127737152346578963737793921464209293493934797279675058678740806494746493659 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (556988044974541409412125469360541502670066194633549968237791568319895704379892581962800568784890686915686653438816884371779605837035789936873474533803570458310331292288721 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G015082P08AtanShifted.hi) = N3.frac (556988044974541409412125469360541502670066194633549968237791568319895704379892581962800568784890686915686653438816884371779605837035789936873474533803570458310331292288721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (444342600051033999351262938770834809542272341228515695620334909790352364743825770585413971443978961805271576178929367120536170946932775281593097316648959269 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (556988044974868813917322250901294546319382436823582721498784057589865949608147587870524815818818434331998702582091667547039579522722261631290631356458438683584527868524847 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G015082P08AtanShifted.lo) = N3.frac (556988044974868813917322250901294546319382436823582721498784057589865949608147587870524815818818434331998702582091667547039579522722261631290631356458438683584527868524847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G015082P08AtanPositive.lo = N3.frac (556988044974541409412125469360541502670066194633549968237791568319895704379892581962800568784890686915686653438816884371779605837035789936873474533803570458310331292288721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b06b18426ff6ce7b
  have hBridge46 : q11EdgeS000G015082P08AtanPositive.hi = N3.frac (556988044974868813917322250901294546319382436823582721498784057589865949608147587870524815818818434331998702582091667547039579522722261631290631356458438683584527868524847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_143752e0fce396d0
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (556988044974541409412125469360541502670066194633549968237791568319895704379892581962800568784890686915686653438816884371779605837035789936873474533803570458310331292288721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (556988044974541409412125469360541502670066194633549968237791568319895704379892581962800568784890686915686653438816884371779605837035789936873474533803570458310331292288721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G015082P08AtanShifted.hi) = q11EdgeS000G015082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (556988044974868813917322250901294546319382436823582721498784057589865949608147587870524815818818434331998702582091667547039579522722261631290631356458438683584527868524847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (556988044974868813917322250901294546319382436823582721498784057589865949608147587870524815818818434331998702582091667547039579522722261631290631356458438683584527868524847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G015082P08AtanShifted.lo) = q11EdgeS000G015082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G015082P08AtanValue_exact : atanI q11EdgeS000G015082P08AtanArgument = q11EdgeS000G015082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G015082P08AtanArgument q11EdgeS000G015082P08AtanMagnitude q11EdgeS000G015082P08AtanPositive q11EdgeS000G015082P08AtanValue
    q11EdgeS000G015082P08AtanMagnitude_exact q11EdgeS000G015082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082P08AtanArgument = N3.frac (5781010435220433787079) (136128030950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (136128030950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136128030949999999999 rfl
  have hInt7 : (0 : Int) * 136128030950000000000 ≤ (5781010435220433787079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5781010435220433787079 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G015082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G015082P08AtanPositive.lo = N3.frac (556988044974541409412125469360541502670066194633549968237791568319895704379892581962800568784890686915686653438816884371779605837035789936873474533803570458310331292288721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b06b18426ff6ce7b
  have hBridge10 : q11EdgeS000G015082P08AtanPositive.hi = N3.frac (556988044974868813917322250901294546319382436823582721498784057589865949608147587870524815818818434331998702582091667547039579522722261631290631356458438683584527868524847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_143752e0fce396d0
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1701222919233 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (556988044974541409412125469360541502670066194633549968237791568319895704379892581962800568784890686915686653438816884371779605837035789936873474533803570458310331292288721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 206178577621402785130782700832274789289766080102142851469730151581848264481054043715359043415953471004076380074978570035251817483456818019205796638977105742201263275114496 rfl
  have hInt13 : (556988044974541409412125469360541502670066194633549968237791568319895704379892581962800568784890686915686653438816884371779605837035789936873474533803570458310331292288721 : Int) * 1099511627776 < ((1701222919233 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 153806480807995922229432460040770141890894664438896829785823705048743402655294992721938078920033718348613294452672658965261344921595446458546116264498094257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS000G015082P08AtanPositive.lo) = N3.frac (1701222919233) 1099511627776 := root129_rdn_cert (1701222919233 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1701222919235 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (556988044974868813917322250901294546319382436823582721498784057589865949608147587870524815818818434331998702582091667547039579522722261631290631356458438683584527868524847 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 206178579642113200840215843645310617867464996309927212749374540955814810967088315295899381562205769935549797830878900162797339789161503200572199957514047210190240871350271 rfl
  have hInt17 : (556988044974868813917322250901294546319382436823582721498784057589865949608147587870524815818818434331998702582091667547039579522722261631290631356458438683584527868524847 : Int) * 1099511627776 ≤ (1701222919235 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 153806478787285506519999317227734313313195748231112468506179315674776856169260721141397740773781419417139876696772328837715822615890761277179712945961152789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS000G015082P08AtanPositive.hi) = N3.frac (1701222919235) 1099511627776 := root129_rup_cert (1701222919235 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G015082P08AtanValue.lo = N3.frac (1701222919233) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G015082P08AtanValue.hi = N3.frac (1701222919235) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1701222919233 : Int) * 1099511627776 = (1701222919233 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G015082P08AtanPositive.lo) = q11EdgeS000G015082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1701222919235 : Int) * 1099511627776 = (1701222919235 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G015082P08AtanPositive.hi) = q11EdgeS000G015082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G015082P08 : EV := ⟨⟨((-520055033555 : Rat) / 549755813888), ((-520055032563 : Rat) / 549755813888)⟩, ⟨((319466177881 : Rat) / 2199023255552), ((4991659083 : Rat) / 34359738368)⟩, ⟨((1701222919233 : Rat) / 1099511627776), ((1701222919235 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G015082P08AtU_exact : edge q11EdgeS000G015082P08U q11EdgeS000G015082Y = q11EdgeS000G015082P08 := by
  refine q11Edge082_exact q11EdgeS000G015082P08U q11EdgeS000G015082Y q11EdgeS000G015082P08LogArgument q11EdgeS000G015082P08AtanArgument q11EdgeS000G015082P08LogValue q11EdgeS000G015082P08AtanValue q11EdgeS000G015082P08
    q11EdgeS000G015082P08LogArgument_exact q11EdgeS000G015082P08AtanArgument_exact q11EdgeS000G015082P08LogValue_exact q11EdgeS000G015082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082P08U = N3.frac (5781010435220433787079) (5000706731023829605000) := rfl
  have hBridge5 : q11EdgeS000G015082Y = N3.frac (27225606190000000) (1000141346204765921) := rfl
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
  have hInt17 : 0 < (5000706731023829605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5000706731023829604999 rfl
  have hInt18 : (0 : Int) * 5000706731023829605000 ≤ (5781010435220433787079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5781010435220433787079 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G015082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000141346204765921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000141346204765920 rfl
  have hInt22 : (0 : Int) * 1000141346204765921 ≤ (27225606190000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27225606190000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G015082P08LogValue.lo = N3.frac (319466177881) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G015082P08LogValue.hi = N3.frac (4991659083) (17179869184) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (319466177881 : Int) * (2199023255552 : Int) = (319466177881 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P08LogValue.lo) = N3.frac (319466177881) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4991659083 : Int) * (34359738368 : Int) = (4991659083 : Int) * 2 * 17179869184 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P08LogValue.hi) = N3.frac (4991659083) (34359738368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G015082P08AtanValue.lo = N3.frac (1701222919233) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G015082P08AtanValue.hi = N3.frac (1701222919235) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((319466177881 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1879557077671 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1879557077671) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (845897722747447798159816785920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5781010435220433787079 : Int) * (-1879557077671 : Int) * (845897722747447798159816785920000 : Int) = (-835826083046805721657473590708693 : Int) * 5000706731023829605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G015082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P08LogValue.lo) - (1 : Rat))) = N3.frac (-835826083046805721657473590708693) (845897722747447798159816785920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000141346204765921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8591148746653766700060639232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (27225606190000000 : Int) * (1701222919233 : Int) * (8591148746653766700060639232 : Int) = (361850197190936209783359375 : Int) * 1000141346204765921 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G015082Y * q11EdgeS000G015082P08AtanValue.lo) = N3.frac (361850197190936209783359375) (8591148746653766700060639232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (845897722747447798159816785920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8591148746653766700060639232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10996670395716821376077618216960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-835826083046805721657473590708693 : Int) * 8591148746653766700060639232 + (361850197190936209783359375 : Int) * 845897722747447798159816785920000) * (10996670395716821376077618216960000 : Int) = (-10402570827204076033024456679213009 : Int) * 845897722747447798159816785920000 * 8591148746653766700060639232 := rfl
  have hBridge57 : ((q11EdgeS000G015082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082P08AtanValue.lo)) = N3.frac (-10402570827204076033024456679213009) (10996670395716821376077618216960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4991659083 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (-29368079285 : Int) * 34359738368 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P08LogValue.hi) - (1 : Rat)) = N3.frac (-29368079285) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (34364594986615066800242556928000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5781010435220433787079 : Int) * (-29368079285 : Int) * (34364594986615066800242556928000 : Int) = (-33955434561793211182205776111703 : Int) * 5000706731023829605000 * 34359738368 := rfl
  have hBridge67 : (q11EdgeS000G015082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P08LogValue.hi) - (1 : Rat))) = N3.frac (-33955434561793211182205776111703) (34364594986615066800242556928000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000141346204765921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8591148746653766700060639232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (27225606190000000 : Int) * (1701222919235 : Int) * (8591148746653766700060639232 : Int) = (361850197191361609880078125 : Int) * 1000141346204765921 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G015082Y * q11EdgeS000G015082P08AtanValue.hi) = N3.frac (361850197191361609880078125) (8591148746653766700060639232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (34364594986615066800242556928000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8591148746653766700060639232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (34364594986615066800242556928000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-33955434561793211182205776111703 : Int) * 8591148746653766700060639232 + (361850197191361609880078125 : Int) * 34364594986615066800242556928000) * (34364594986615066800242556928000 : Int) = (-32508033773027764742685463611703 : Int) * 34364594986615066800242556928000 * 8591148746653766700060639232 := rfl
  have hBridge77 : ((q11EdgeS000G015082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082P08AtanValue.hi)) = N3.frac (-32508033773027764742685463611703) (34364594986615066800242556928000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10996670395716821376077618216960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-1040110067110 : Int) * 10996670395716821376077618216960000 ≤ (-10402570827204076033024456679213009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1288876015184936431733151960662016 rfl
  have hInt80 : (-10402570827204076033024456679213009 : Int) * 1099511627776 < ((-1040110067110 : Int)+1) * 10996670395716821376077618216960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9707794380531884944344466256297983 rfl
  have hBridge81 : (rdn ((q11EdgeS000G015082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082P08AtanValue.lo))) = N3.frac (-1040110067110) 1099511627776 := root129_rdn_cert (-1040110067110 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (34364594986615066800242556928000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-1040110065126 : Int)-1) * 34364594986615066800242556928000 < (-32508033773027764742685463611703 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12234286606865500502303516393471 rfl
  have hInt84 : (-32508033773027764742685463611703 : Int) * 1099511627776 ≤ (-1040110065126 : Int) * 34364594986615066800242556928000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22130308379749566297939040534528 rfl
  have hBridge85 : (rup ((q11EdgeS000G015082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082P08AtanValue.hi))) = N3.frac (-1040110065126) 1099511627776 := root129_rup_cert (-1040110065126 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G015082P08.g.lo = N3.frac (-520055033555) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-1040110067110 : Int) * 549755813888 = (-520055033555 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G015082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082P08AtanValue.lo))) = q11EdgeS000G015082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G015082P08.g.hi = N3.frac (-520055032563) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-1040110065126 : Int) * 549755813888 = (-520055032563 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G015082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082P08AtanValue.hi))) = q11EdgeS000G015082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G015082P08.l.lo = N3.frac (319466177881) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (319466177881 : Int) * 2199023255552 = (319466177881 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P08LogValue.lo) = q11EdgeS000G015082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G015082P08.l.hi = N3.frac (4991659083) (34359738368) := rfl
  have hInt102 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4991659083 : Int) * 34359738368 = (4991659083 : Int) * 34359738368 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P08LogValue.hi) = q11EdgeS000G015082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G015082P08.a.lo = N3.frac (1701222919233) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1701222919233 : Int) * 1099511627776 = (1701222919233 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G015082P08AtanValue.lo = q11EdgeS000G015082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G015082P08.a.hi = N3.frac (1701222919235) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1701222919235 : Int) * 1099511627776 = (1701222919235 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G015082P08AtanValue.hi = q11EdgeS000G015082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G015082P08_exact : edge (q11EdgeS000G015082X - pinnedEdge 8) q11EdgeS000G015082Y = q11EdgeS000G015082P08 := by
  rw [q11EdgeS000G015082P08U_exact]
  exact q11EdgeS000G015082P08AtU_exact

end Li2Lean.P0.Q11Data
end
