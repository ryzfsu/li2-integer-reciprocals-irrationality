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
def q11EdgeS000G015082F02U : Rat := ((24533660676559794805829 : Rat) / 5000706731023829605000)
def q11EdgeS000G015082F02LogArgument : Rat := ((601919037033386732763007855985441127812377241 : Rat) / 25007067809707036093241710360074456025000000)
def q11EdgeS000G015082F02AtanArgument : Rat := ((24533660676559794805829 : Rat) / 136128030950000000000)
theorem q11EdgeS000G015082F02U_exact : q11EdgeS000G015082X + frequencyEdge 2 = q11EdgeS000G015082F02U := by
  have hBridge1 : q11EdgeS000G015082X = N3.frac (12031893849000220793329) (5000706731023829605000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031893849000220793329 : Int) * 2 + (5 : Int) * 5000706731023829605000) * (5000706731023829605000 : Int) = (24533660676559794805829 : Int) * 5000706731023829605000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G015082X + frequencyEdge 2) = N3.frac (24533660676559794805829) (5000706731023829605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G015082F02U = N3.frac (24533660676559794805829) (5000706731023829605000) := rfl
  have hInt9 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24533660676559794805829 : Int) * 5000706731023829605000 = (24533660676559794805829 : Int) * 5000706731023829605000 := rfl
  have hBridge12 : (q11EdgeS000G015082X + frequencyEdge 2) = q11EdgeS000G015082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G015082F02LogArgument_exact : q11EdgeS000G015082F02U ^ 2 + q11EdgeS000G015082Y ^ 2 = q11EdgeS000G015082F02LogArgument := by
  have hBridge1 : q11EdgeS000G015082F02U = N3.frac (24533660676559794805829) (5000706731023829605000) := rfl
  have hInt2 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24533660676559794805829 : Int) * (24533660676559794805829 : Int) * (25007067809707036093241710360074456025000000 : Int) = (601900506192576408605105355985441127812377241 : Int) * 5000706731023829605000 * 5000706731023829605000 := rfl
  have hBridge6 : (q11EdgeS000G015082F02U * q11EdgeS000G015082F02U) = N3.frac (601900506192576408605105355985441127812377241) (25007067809707036093241710360074456025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082F02U ^ 2) = (q11EdgeS000G015082F02U * q11EdgeS000G015082F02U) := pow_two q11EdgeS000G015082F02U
  have hBridge8 : (q11EdgeS000G015082F02U ^ 2) = N3.frac (601900506192576408605105355985441127812377241) (25007067809707036093241710360074456025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((601900506192576408605105355985441127812377241 : Int) * 1000282712388281443729668414402978241 + (741233632412966316100000000000000 : Int) * 25007067809707036093241710360074456025000000) * (25007067809707036093241710360074456025000000 : Int) = (601919037033386732763007855985441127812377241 : Int) * 25007067809707036093241710360074456025000000 * 1000282712388281443729668414402978241 := rfl
  have hBridge21 : ((q11EdgeS000G015082F02U ^ 2) + (q11EdgeS000G015082Y ^ 2)) = N3.frac (601919037033386732763007855985441127812377241) (25007067809707036093241710360074456025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G015082F02LogArgument = N3.frac (601919037033386732763007855985441127812377241) (25007067809707036093241710360074456025000000) := rfl
  have hInt23 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (601919037033386732763007855985441127812377241 : Int) * 25007067809707036093241710360074456025000000 = (601919037033386732763007855985441127812377241 : Int) * 25007067809707036093241710360074456025000000 := rfl
  have hBridge26 : ((q11EdgeS000G015082F02U ^ 2) + (q11EdgeS000G015082Y ^ 2)) = q11EdgeS000G015082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G015082F02AtanArgument_exact : q11EdgeS000G015082F02U / q11EdgeS000G015082Y = q11EdgeS000G015082F02AtanArgument := by
  have hBridge1 : q11EdgeS000G015082F02U = N3.frac (24533660676559794805829) (5000706731023829605000) := rfl
  have hBridge2 : q11EdgeS000G015082Y = N3.frac (27225606190000000) (1000141346204765921) := rfl
  have hInt3 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000141346204765921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (136128030950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (27225606190000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24533660676559794805829 : Int) * 1000141346204765921 * (136128030950000000000 : Int) = (24533660676559794805829 : Int) * 5000706731023829605000 * (27225606190000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G015082F02U / q11EdgeS000G015082Y) = N3.frac (24533660676559794805829) (136128030950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G015082F02AtanArgument = N3.frac (24533660676559794805829) (136128030950000000000) := rfl
  have hInt10 : (136128030950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (136128030950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24533660676559794805829 : Int) * 136128030950000000000 = (24533660676559794805829 : Int) * 136128030950000000000 := rfl
  have hBridge13 : (q11EdgeS000G015082F02U / q11EdgeS000G015082Y) = q11EdgeS000G015082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G015082F02LogK : Int := 5
def q11EdgeS000G015082F02LogDown : Rat := ((827037411525 : Rat) / 1099511627776)
def q11EdgeS000G015082F02LogUp : Rat := ((413518705763 : Rat) / 549755813888)
def q11EdgeS000G015082F02LogY : Rat := ((-272474216251 : Rat) / 1926549039301)
theorem q11EdgeS000G015082F02LogK_exact : logRed q11EdgeS000G015082F02LogArgument = q11EdgeS000G015082F02LogK := by
  have hBridge1 : q11EdgeS000G015082F02LogArgument = N3.frac (601919037033386732763007855985441127812377241) (25007067809707036093241710360074456025000000) := rfl
  have hInt2 : (25007067809707036093241710360074456025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-785710166238572610233500319928109423423639 : Int) * 601919037033386732763007855985441127812377241 + (18912009606583474505110543699497286132455585 : Int) * 25007067809707036093241710360074456025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G015082F02LogArgument.num = (601919037033386732763007855985441127812377241 : Int) ∧ q11EdgeS000G015082F02LogArgument.den = (25007067809707036093241710360074456025000000 : Nat) := N3.canonical hInt2 (-785710166238572610233500319928109423423639) (18912009606583474505110543699497286132455585) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 601919037033386732763007855985441127812377241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (601919037033386732763007855985441127812377241 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 601919037033386732763007855985441127812377241 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25007067809707036093241710360074456025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25007067809707036093241710360074456025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25007067809707036093241710360074456025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (400113084955312577491867365761191296400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (601919037033386732763007855985441127812377241 : Int) * 1 * (400113084955312577491867365761191296400000000 : Int) = (601919037033386732763007855985441127812377241 : Int) * 25007067809707036093241710360074456025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS000G015082F02LogArgument / pow2z (4 : Int)) = N3.frac (601919037033386732763007855985441127812377241) (400113084955312577491867365761191296400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (400113084955312577491867365761191296400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 400113084955312577491867365761191296399999999 rfl
  have hInt41 : (4 : Int) * 400113084955312577491867365761191296400000000 < (601919037033386732763007855985441127812377241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 205304771278909888321554104911558197837131722 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G015082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS000G015082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G015082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 601919037033386732763007855985441127812377241 : Int) - (Nat.log2 25007067809707036093241710360074456025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G015082F02LogArgument (4) he hBridge42
theorem q11EdgeS000G015082F02LogDown_exact : rdn (q11EdgeS000G015082F02LogArgument / pow2z q11EdgeS000G015082F02LogK) = q11EdgeS000G015082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G015082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G015082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G015082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082F02LogArgument = N3.frac (601919037033386732763007855985441127812377241) (25007067809707036093241710360074456025000000) := rfl
  have hInt10 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (800226169910625154983734731522382592800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (601919037033386732763007855985441127812377241 : Int) * 1 * (800226169910625154983734731522382592800000000 : Int) = (601919037033386732763007855985441127812377241 : Int) * 25007067809707036093241710360074456025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082F02LogArgument / pow2z q11EdgeS000G015082F02LogK) = N3.frac (601919037033386732763007855985441127812377241) (800226169910625154983734731522382592800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (800226169910625154983734731522382592800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (827037411525 : Int) * 800226169910625154983734731522382592800000000 ≤ (601919037033386732763007855985441127812377241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 493203826077151936916036848374064152085846016 rfl
  have hInt18 : (601919037033386732763007855985441127812377241 : Int) * 1099511627776 < ((827037411525 : Int)+1) * 800226169910625154983734731522382592800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 307022343833473218067697883148318440714153983 rfl
  have hBridge19 : (rdn (q11EdgeS000G015082F02LogArgument / pow2z q11EdgeS000G015082F02LogK)) = N3.frac (827037411525) 1099511627776 := root129_rdn_cert (827037411525 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G015082F02LogDown = N3.frac (827037411525) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (827037411525 : Int) * 1099511627776 = (827037411525 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G015082F02LogArgument / pow2z q11EdgeS000G015082F02LogK)) = q11EdgeS000G015082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G015082F02LogUp_exact : rup (q11EdgeS000G015082F02LogArgument / pow2z q11EdgeS000G015082F02LogK) = q11EdgeS000G015082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G015082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G015082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G015082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082F02LogArgument = N3.frac (601919037033386732763007855985441127812377241) (25007067809707036093241710360074456025000000) := rfl
  have hInt10 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (800226169910625154983734731522382592800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (601919037033386732763007855985441127812377241 : Int) * 1 * (800226169910625154983734731522382592800000000 : Int) = (601919037033386732763007855985441127812377241 : Int) * 25007067809707036093241710360074456025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082F02LogArgument / pow2z q11EdgeS000G015082F02LogK) = N3.frac (601919037033386732763007855985441127812377241) (800226169910625154983734731522382592800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (800226169910625154983734731522382592800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((827037411526 : Int)-1) * 800226169910625154983734731522382592800000000 < (601919037033386732763007855985441127812377241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 493203826077151936916036848374064152085846015 rfl
  have hInt18 : (601919037033386732763007855985441127812377241 : Int) * 1099511627776 ≤ (827037411526 : Int) * 800226169910625154983734731522382592800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 307022343833473218067697883148318440714153984 rfl
  have hBridge19 : (rup (q11EdgeS000G015082F02LogArgument / pow2z q11EdgeS000G015082F02LogK)) = N3.frac (827037411526) 1099511627776 := root129_rup_cert (827037411526 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G015082F02LogUp = N3.frac (413518705763) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (827037411526 : Int) * 549755813888 = (413518705763 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G015082F02LogArgument / pow2z q11EdgeS000G015082F02LogK)) = q11EdgeS000G015082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G015082F02LogY_exact : logCoordinate q11EdgeS000G015082F02LogDown = q11EdgeS000G015082F02LogY := by
  have hBridge1 : q11EdgeS000G015082F02LogDown = N3.frac (827037411525) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((827037411525 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-272474216251 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G015082F02LogDown - (1 : Rat)) = N3.frac (-272474216251) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((827037411525 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1926549039301 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G015082F02LogDown + (1 : Rat)) = N3.frac (1926549039301) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1926549039301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1926549039301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-272474216251 : Int) * 1099511627776 * (1926549039301 : Int) = (-272474216251 : Int) * 1099511627776 * (1926549039301 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G015082F02LogDown - (1 : Rat)) / (q11EdgeS000G015082F02LogDown + (1 : Rat))) = N3.frac (-272474216251) (1926549039301) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G015082F02LogDown = ((q11EdgeS000G015082F02LogDown - (1 : Rat)) / (q11EdgeS000G015082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G015082F02LogDown = N3.frac (-272474216251) (1926549039301) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G015082F02LogY = N3.frac (-272474216251) (1926549039301) := rfl
  have hInt23 : (1926549039301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1926549039301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-272474216251 : Int) * 1926549039301 = (-272474216251 : Int) * 1926549039301 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G015082F02LogDown = q11EdgeS000G015082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G015082F02LogH0 : Rat := ((2457112459624721632521541823367379283793723809319730288618900115555092515258941945884332016766175454890224385287707808178512908 : Rat) / 2440641104465345973792925554217192760169256701800156954774510907979671174491614725626878161679548164908119465021789379414998465)
def q11EdgeS000G015082F02LogH1 : Rat := ((221859744018547856214591669081262050390933609460084308578183654555811491307984156269342885288773229443 : Rat) / 657572715421489449112868854774282566013820818950720614089094459964510963218343416701974913865069199465)
def q11EdgeS000G015082F02LogH2 : Rat := ((35947734997031644737612928209343440059222744450955276510388328680738564936288 : Rat) / 177167333318970048258290925609791446663962679659439724842870098095211994800465)
def q11EdgeS000G015082F02LogH3 : Rat := ((1385380130110335577207733442968755038848584396890239 : Rat) / 9546705104768788114356977633680293804218969230360293)
def q11EdgeS000G015082F02LogH4 : Rat := ((41495682995842036880709620 : Rat) / 367447528882328998214291499)
def q11EdgeS000G015082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G015082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G015082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G015082F02LogP1 : Rat := ((74242198521596712495001 : Rat) / 3711591200831606042568601)
def q11EdgeS000G015082F02LogP2 : Rat := ((5511904041320177082469006989988732318449990001 : Rat) / 13775909242090603339620458345859009818497791097201)
def q11EdgeS000G015082F02LogP3 : Rat := ((409215874067683795892240863645243346437743834155326405319540212485001 : Rat) / 51130543526398282325625086756072567579787209136923441513093823404101585801)
def q11EdgeS000G015082F02LogP4 : Rat := ((30381086160721700390495533134890645724267956095702104062082743676445726415733595636999980001 : Rat) / 189775675446317301331275282763140711692300380649558618784731445877203741188555098615288575430034401)
def q11EdgeS000G015082F02LogP5 : Rat := ((2255558630046034966747657190491100577050647688151451589430688694002771743218626870016588214941562884497983812475001 : Rat) / 704369727118425966462604777551859382444229928369453666601590449633382734341014350830267867728585328977812255417543832443001)
def q11EdgeS000G015082F02LogP6 : Rat := ((167457631588978443387943005896588685117681224893188091240774060653393055216042647741301893758625387756900100486236590897769588955649970001 : Rat) / 2614332481304909296248178635888694450544234062808469710952633477749042532019995361643794390192374871661142478008755716298706723293306092882964811601)
theorem q11EdgeS000G015082F02LogH6_exact : hsum (q11EdgeS000G015082F02LogY ^ 2) 6 0 = q11EdgeS000G015082F02LogH6 := by
  have hBridge1 : q11EdgeS000G015082F02LogY = N3.frac (-272474216251) (1926549039301) := rfl
  have hInt2 : (1926549039301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926549039301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3711591200831606042568601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272474216251 : Int) * (-272474216251 : Int) * (3711591200831606042568601 : Int) = (74242198521596712495001 : Int) * 1926549039301 * 1926549039301 := rfl
  have hBridge6 : (q11EdgeS000G015082F02LogY * q11EdgeS000G015082F02LogY) = N3.frac (74242198521596712495001) (3711591200831606042568601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082F02LogY ^ 2) = (q11EdgeS000G015082F02LogY * q11EdgeS000G015082F02LogY) := pow_two q11EdgeS000G015082F02LogY
  have hBridge8 : (q11EdgeS000G015082F02LogY ^ 2) = N3.frac (74242198521596712495001) (3711591200831606042568601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G015082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G015082F02LogH5_exact : hsum (q11EdgeS000G015082F02LogY ^ 2) 5 1 = q11EdgeS000G015082F02LogH5 := by
  have hBridge1 : q11EdgeS000G015082F02LogY = N3.frac (-272474216251) (1926549039301) := rfl
  have hInt2 : (1926549039301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926549039301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3711591200831606042568601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272474216251 : Int) * (-272474216251 : Int) * (3711591200831606042568601 : Int) = (74242198521596712495001 : Int) * 1926549039301 * 1926549039301 := rfl
  have hBridge6 : (q11EdgeS000G015082F02LogY * q11EdgeS000G015082F02LogY) = N3.frac (74242198521596712495001) (3711591200831606042568601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082F02LogY ^ 2) = (q11EdgeS000G015082F02LogY * q11EdgeS000G015082F02LogY) := pow_two q11EdgeS000G015082F02LogY
  have hBridge8 : (q11EdgeS000G015082F02LogY ^ 2) = N3.frac (74242198521596712495001) (3711591200831606042568601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3711591200831606042568601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74242198521596712495001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3711591200831606042568601 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G015082F02LogY ^ 2) * q11EdgeS000G015082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G015082F02LogY ^ 2) * q11EdgeS000G015082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G015082F02LogY ^ 2) * q11EdgeS000G015082F02LogH6)) = q11EdgeS000G015082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082F02LogY ^ 2) 5 0 q11EdgeS000G015082F02LogH6 q11EdgeS000G015082F02LogH5 q11EdgeS000G015082F02LogH6_exact hBridge32
theorem q11EdgeS000G015082F02LogH4_exact : hsum (q11EdgeS000G015082F02LogY ^ 2) 4 2 = q11EdgeS000G015082F02LogH4 := by
  have hBridge1 : q11EdgeS000G015082F02LogY = N3.frac (-272474216251) (1926549039301) := rfl
  have hInt2 : (1926549039301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926549039301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3711591200831606042568601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272474216251 : Int) * (-272474216251 : Int) * (3711591200831606042568601 : Int) = (74242198521596712495001 : Int) * 1926549039301 * 1926549039301 := rfl
  have hBridge6 : (q11EdgeS000G015082F02LogY * q11EdgeS000G015082F02LogY) = N3.frac (74242198521596712495001) (3711591200831606042568601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082F02LogY ^ 2) = (q11EdgeS000G015082F02LogY * q11EdgeS000G015082F02LogY) := pow_two q11EdgeS000G015082F02LogY
  have hBridge8 : (q11EdgeS000G015082F02LogY ^ 2) = N3.frac (74242198521596712495001) (3711591200831606042568601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082F02LogH4 = N3.frac (41495682995842036880709620) (367447528882328998214291499) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3711591200831606042568601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40827503209147666468254611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74242198521596712495001 : Int) * (1 : Int) * (40827503209147666468254611 : Int) = (74242198521596712495001 : Int) * 3711591200831606042568601 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G015082F02LogY ^ 2) * q11EdgeS000G015082F02LogH5) = N3.frac (74242198521596712495001) (40827503209147666468254611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40827503209147666468254611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (367447528882328998214291499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40827503209147666468254611 + (74242198521596712495001 : Int) * 9) * (367447528882328998214291499 : Int) = (41495682995842036880709620 : Int) * 9 * 40827503209147666468254611 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G015082F02LogY ^ 2) * q11EdgeS000G015082F02LogH5)) = N3.frac (41495682995842036880709620) (367447528882328998214291499) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (367447528882328998214291499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (367447528882328998214291499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41495682995842036880709620 : Int) * 367447528882328998214291499 = (41495682995842036880709620 : Int) * 367447528882328998214291499 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G015082F02LogY ^ 2) * q11EdgeS000G015082F02LogH5)) = q11EdgeS000G015082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082F02LogY ^ 2) 4 1 q11EdgeS000G015082F02LogH5 q11EdgeS000G015082F02LogH4 q11EdgeS000G015082F02LogH5_exact hBridge32
theorem q11EdgeS000G015082F02LogH3_exact : hsum (q11EdgeS000G015082F02LogY ^ 2) 3 3 = q11EdgeS000G015082F02LogH3 := by
  have hBridge1 : q11EdgeS000G015082F02LogY = N3.frac (-272474216251) (1926549039301) := rfl
  have hInt2 : (1926549039301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926549039301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3711591200831606042568601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272474216251 : Int) * (-272474216251 : Int) * (3711591200831606042568601 : Int) = (74242198521596712495001 : Int) * 1926549039301 * 1926549039301 := rfl
  have hBridge6 : (q11EdgeS000G015082F02LogY * q11EdgeS000G015082F02LogY) = N3.frac (74242198521596712495001) (3711591200831606042568601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082F02LogY ^ 2) = (q11EdgeS000G015082F02LogY * q11EdgeS000G015082F02LogY) := pow_two q11EdgeS000G015082F02LogY
  have hBridge8 : (q11EdgeS000G015082F02LogY ^ 2) = N3.frac (74242198521596712495001) (3711591200831606042568601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082F02LogH3 = N3.frac (1385380130110335577207733442968755038848584396890239) (9546705104768788114356977633680293804218969230360293) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082F02LogH4 = N3.frac (41495682995842036880709620) (367447528882328998214291499) := rfl
  have hInt19 : (3711591200831606042568601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (367447528882328998214291499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1363815014966969730622425376240041972031281318622899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74242198521596712495001 : Int) * (41495682995842036880709620 : Int) * (1363815014966969730622425376240041972031281318622899 : Int) = (3080730734766549512186866675530438116757582609620 : Int) * 3711591200831606042568601 * 367447528882328998214291499 := rfl
  have hBridge23 : ((q11EdgeS000G015082F02LogY ^ 2) * q11EdgeS000G015082F02LogH4) = N3.frac (3080730734766549512186866675530438116757582609620) (1363815014966969730622425376240041972031281318622899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1363815014966969730622425376240041972031281318622899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9546705104768788114356977633680293804218969230360293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1363815014966969730622425376240041972031281318622899 + (3080730734766549512186866675530438116757582609620 : Int) * 7) * (9546705104768788114356977633680293804218969230360293 : Int) = (1385380130110335577207733442968755038848584396890239 : Int) * 7 * 1363815014966969730622425376240041972031281318622899 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G015082F02LogY ^ 2) * q11EdgeS000G015082F02LogH4)) = N3.frac (1385380130110335577207733442968755038848584396890239) (9546705104768788114356977633680293804218969230360293) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9546705104768788114356977633680293804218969230360293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9546705104768788114356977633680293804218969230360293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1385380130110335577207733442968755038848584396890239 : Int) * 9546705104768788114356977633680293804218969230360293 = (1385380130110335577207733442968755038848584396890239 : Int) * 9546705104768788114356977633680293804218969230360293 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G015082F02LogY ^ 2) * q11EdgeS000G015082F02LogH4)) = q11EdgeS000G015082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082F02LogY ^ 2) 3 2 q11EdgeS000G015082F02LogH4 q11EdgeS000G015082F02LogH3 q11EdgeS000G015082F02LogH4_exact hBridge32
theorem q11EdgeS000G015082F02LogH2_exact : hsum (q11EdgeS000G015082F02LogY ^ 2) 2 4 = q11EdgeS000G015082F02LogH2 := by
  have hBridge1 : q11EdgeS000G015082F02LogY = N3.frac (-272474216251) (1926549039301) := rfl
  have hInt2 : (1926549039301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926549039301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3711591200831606042568601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272474216251 : Int) * (-272474216251 : Int) * (3711591200831606042568601 : Int) = (74242198521596712495001 : Int) * 1926549039301 * 1926549039301 := rfl
  have hBridge6 : (q11EdgeS000G015082F02LogY * q11EdgeS000G015082F02LogY) = N3.frac (74242198521596712495001) (3711591200831606042568601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082F02LogY ^ 2) = (q11EdgeS000G015082F02LogY * q11EdgeS000G015082F02LogY) := pow_two q11EdgeS000G015082F02LogY
  have hBridge8 : (q11EdgeS000G015082F02LogY ^ 2) = N3.frac (74242198521596712495001) (3711591200831606042568601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082F02LogH2 = N3.frac (35947734997031644737612928209343440059222744450955276510388328680738564936288) (177167333318970048258290925609791446663962679659439724842870098095211994800465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082F02LogH3 = N3.frac (1385380130110335577207733442968755038848584396890239) (9546705104768788114356977633680293804218969230360293) := rfl
  have hInt19 : (3711591200831606042568601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9546705104768788114356977633680293804218969230360293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (35433466663794009651658185121958289332792535931887944968574019619042398960093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74242198521596712495001 : Int) * (1385380130110335577207733442968755038848584396890239 : Int) * (35433466663794009651658185121958289332792535931887944968574019619042398960093 : Int) = (102853666647527017190948617477030145286041703813466308362861812339233195239 : Int) * 3711591200831606042568601 * 9546705104768788114356977633680293804218969230360293 := rfl
  have hBridge23 : ((q11EdgeS000G015082F02LogY ^ 2) * q11EdgeS000G015082F02LogH3) = N3.frac (102853666647527017190948617477030145286041703813466308362861812339233195239) (35433466663794009651658185121958289332792535931887944968574019619042398960093) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (35433466663794009651658185121958289332792535931887944968574019619042398960093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (177167333318970048258290925609791446663962679659439724842870098095211994800465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 35433466663794009651658185121958289332792535931887944968574019619042398960093 + (102853666647527017190948617477030145286041703813466308362861812339233195239 : Int) * 5) * (177167333318970048258290925609791446663962679659439724842870098095211994800465 : Int) = (35947734997031644737612928209343440059222744450955276510388328680738564936288 : Int) * 5 * 35433466663794009651658185121958289332792535931887944968574019619042398960093 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G015082F02LogY ^ 2) * q11EdgeS000G015082F02LogH3)) = N3.frac (35947734997031644737612928209343440059222744450955276510388328680738564936288) (177167333318970048258290925609791446663962679659439724842870098095211994800465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (177167333318970048258290925609791446663962679659439724842870098095211994800465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (177167333318970048258290925609791446663962679659439724842870098095211994800465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35947734997031644737612928209343440059222744450955276510388328680738564936288 : Int) * 177167333318970048258290925609791446663962679659439724842870098095211994800465 = (35947734997031644737612928209343440059222744450955276510388328680738564936288 : Int) * 177167333318970048258290925609791446663962679659439724842870098095211994800465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G015082F02LogY ^ 2) * q11EdgeS000G015082F02LogH3)) = q11EdgeS000G015082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082F02LogY ^ 2) 2 3 q11EdgeS000G015082F02LogH3 q11EdgeS000G015082F02LogH2 q11EdgeS000G015082F02LogH3_exact hBridge32
theorem q11EdgeS000G015082F02LogH1_exact : hsum (q11EdgeS000G015082F02LogY ^ 2) 1 5 = q11EdgeS000G015082F02LogH1 := by
  have hBridge1 : q11EdgeS000G015082F02LogY = N3.frac (-272474216251) (1926549039301) := rfl
  have hInt2 : (1926549039301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926549039301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3711591200831606042568601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272474216251 : Int) * (-272474216251 : Int) * (3711591200831606042568601 : Int) = (74242198521596712495001 : Int) * 1926549039301 * 1926549039301 := rfl
  have hBridge6 : (q11EdgeS000G015082F02LogY * q11EdgeS000G015082F02LogY) = N3.frac (74242198521596712495001) (3711591200831606042568601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082F02LogY ^ 2) = (q11EdgeS000G015082F02LogY * q11EdgeS000G015082F02LogY) := pow_two q11EdgeS000G015082F02LogY
  have hBridge8 : (q11EdgeS000G015082F02LogY ^ 2) = N3.frac (74242198521596712495001) (3711591200831606042568601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082F02LogH1 = N3.frac (221859744018547856214591669081262050390933609460084308578183654555811491307984156269342885288773229443) (657572715421489449112868854774282566013820818950720614089094459964510963218343416701974913865069199465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082F02LogH2 = N3.frac (35947734997031644737612928209343440059222744450955276510388328680738564936288) (177167333318970048258290925609791446663962679659439724842870098095211994800465) := rfl
  have hInt19 : (3711591200831606042568601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (177167333318970048258290925609791446663962679659439724842870098095211994800465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (657572715421489449112868854774282566013820818950720614089094459964510963218343416701974913865069199465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74242198521596712495001 : Int) * (35947734997031644737612928209343440059222744450955276510388328680738564936288 : Int) * (657572715421489449112868854774282566013820818950720614089094459964510963218343416701974913865069199465 : Int) = (2668838878051373176968717489834528386326669809844103881818834567641170235203017368684580667083496288 : Int) * 3711591200831606042568601 * 177167333318970048258290925609791446663962679659439724842870098095211994800465 := rfl
  have hBridge23 : ((q11EdgeS000G015082F02LogY ^ 2) * q11EdgeS000G015082F02LogH2) = N3.frac (2668838878051373176968717489834528386326669809844103881818834567641170235203017368684580667083496288) (657572715421489449112868854774282566013820818950720614089094459964510963218343416701974913865069199465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (657572715421489449112868854774282566013820818950720614089094459964510963218343416701974913865069199465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (657572715421489449112868854774282566013820818950720614089094459964510963218343416701974913865069199465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 657572715421489449112868854774282566013820818950720614089094459964510963218343416701974913865069199465 + (2668838878051373176968717489834528386326669809844103881818834567641170235203017368684580667083496288 : Int) * 3) * (657572715421489449112868854774282566013820818950720614089094459964510963218343416701974913865069199465 : Int) = (221859744018547856214591669081262050390933609460084308578183654555811491307984156269342885288773229443 : Int) * 3 * 657572715421489449112868854774282566013820818950720614089094459964510963218343416701974913865069199465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G015082F02LogY ^ 2) * q11EdgeS000G015082F02LogH2)) = N3.frac (221859744018547856214591669081262050390933609460084308578183654555811491307984156269342885288773229443) (657572715421489449112868854774282566013820818950720614089094459964510963218343416701974913865069199465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (657572715421489449112868854774282566013820818950720614089094459964510963218343416701974913865069199465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (657572715421489449112868854774282566013820818950720614089094459964510963218343416701974913865069199465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (221859744018547856214591669081262050390933609460084308578183654555811491307984156269342885288773229443 : Int) * 657572715421489449112868854774282566013820818950720614089094459964510963218343416701974913865069199465 = (221859744018547856214591669081262050390933609460084308578183654555811491307984156269342885288773229443 : Int) * 657572715421489449112868854774282566013820818950720614089094459964510963218343416701974913865069199465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G015082F02LogY ^ 2) * q11EdgeS000G015082F02LogH2)) = q11EdgeS000G015082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082F02LogY ^ 2) 1 4 q11EdgeS000G015082F02LogH2 q11EdgeS000G015082F02LogH1 q11EdgeS000G015082F02LogH2_exact hBridge32
theorem q11EdgeS000G015082F02LogH0_exact : hsum (q11EdgeS000G015082F02LogY ^ 2) 0 6 = q11EdgeS000G015082F02LogH0 := by
  have hBridge1 : q11EdgeS000G015082F02LogY = N3.frac (-272474216251) (1926549039301) := rfl
  have hInt2 : (1926549039301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926549039301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3711591200831606042568601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272474216251 : Int) * (-272474216251 : Int) * (3711591200831606042568601 : Int) = (74242198521596712495001 : Int) * 1926549039301 * 1926549039301 := rfl
  have hBridge6 : (q11EdgeS000G015082F02LogY * q11EdgeS000G015082F02LogY) = N3.frac (74242198521596712495001) (3711591200831606042568601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082F02LogY ^ 2) = (q11EdgeS000G015082F02LogY * q11EdgeS000G015082F02LogY) := pow_two q11EdgeS000G015082F02LogY
  have hBridge8 : (q11EdgeS000G015082F02LogY ^ 2) = N3.frac (74242198521596712495001) (3711591200831606042568601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082F02LogH0 = N3.frac (2457112459624721632521541823367379283793723809319730288618900115555092515258941945884332016766175454890224385287707808178512908) (2440641104465345973792925554217192760169256701800156954774510907979671174491614725626878161679548164908119465021789379414998465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082F02LogH1 = N3.frac (221859744018547856214591669081262050390933609460084308578183654555811491307984156269342885288773229443) (657572715421489449112868854774282566013820818950720614089094459964510963218343416701974913865069199465) := rfl
  have hInt19 : (3711591200831606042568601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (657572715421489449112868854774282566013820818950720614089094459964510963218343416701974913865069199465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2440641104465345973792925554217192760169256701800156954774510907979671174491614725626878161679548164908119465021789379414998465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74242198521596712495001 : Int) * (221859744018547856214591669081262050390933609460084308578183654555811491307984156269342885288773229443 : Int) * (2440641104465345973792925554217192760169256701800156954774510907979671174491614725626878161679548164908119465021789379414998465 : Int) = (16471355159375658728616269150186523624467107519573333844389207575421340767327220257453855086627289982104920265918428763514443 : Int) * 3711591200831606042568601 * 657572715421489449112868854774282566013820818950720614089094459964510963218343416701974913865069199465 := rfl
  have hBridge23 : ((q11EdgeS000G015082F02LogY ^ 2) * q11EdgeS000G015082F02LogH1) = N3.frac (16471355159375658728616269150186523624467107519573333844389207575421340767327220257453855086627289982104920265918428763514443) (2440641104465345973792925554217192760169256701800156954774510907979671174491614725626878161679548164908119465021789379414998465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2440641104465345973792925554217192760169256701800156954774510907979671174491614725626878161679548164908119465021789379414998465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2440641104465345973792925554217192760169256701800156954774510907979671174491614725626878161679548164908119465021789379414998465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2440641104465345973792925554217192760169256701800156954774510907979671174491614725626878161679548164908119465021789379414998465 + (16471355159375658728616269150186523624467107519573333844389207575421340767327220257453855086627289982104920265918428763514443 : Int) * 1) * (2440641104465345973792925554217192760169256701800156954774510907979671174491614725626878161679548164908119465021789379414998465 : Int) = (2457112459624721632521541823367379283793723809319730288618900115555092515258941945884332016766175454890224385287707808178512908 : Int) * 1 * 2440641104465345973792925554217192760169256701800156954774510907979671174491614725626878161679548164908119465021789379414998465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G015082F02LogY ^ 2) * q11EdgeS000G015082F02LogH1)) = N3.frac (2457112459624721632521541823367379283793723809319730288618900115555092515258941945884332016766175454890224385287707808178512908) (2440641104465345973792925554217192760169256701800156954774510907979671174491614725626878161679548164908119465021789379414998465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2440641104465345973792925554217192760169256701800156954774510907979671174491614725626878161679548164908119465021789379414998465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2440641104465345973792925554217192760169256701800156954774510907979671174491614725626878161679548164908119465021789379414998465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2457112459624721632521541823367379283793723809319730288618900115555092515258941945884332016766175454890224385287707808178512908 : Int) * 2440641104465345973792925554217192760169256701800156954774510907979671174491614725626878161679548164908119465021789379414998465 = (2457112459624721632521541823367379283793723809319730288618900115555092515258941945884332016766175454890224385287707808178512908 : Int) * 2440641104465345973792925554217192760169256701800156954774510907979671174491614725626878161679548164908119465021789379414998465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G015082F02LogY ^ 2) * q11EdgeS000G015082F02LogH1)) = q11EdgeS000G015082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082F02LogY ^ 2) 0 5 q11EdgeS000G015082F02LogH1 q11EdgeS000G015082F02LogH0 q11EdgeS000G015082F02LogH1_exact hBridge32
theorem q11EdgeS000G015082F02LogP0_exact : (q11EdgeS000G015082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G015082F02LogP0 := by
  have hBridge1 : q11EdgeS000G015082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G015082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G015082F02LogP1_exact : (q11EdgeS000G015082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G015082F02LogP1 := by
  have hBridge1 : q11EdgeS000G015082F02LogP1 = N3.frac (74242198521596712495001) (3711591200831606042568601) := rfl
  have hBridge2 : q11EdgeS000G015082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G015082F02LogY = N3.frac (-272474216251) (1926549039301) := rfl
  have hInt4 : (1926549039301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926549039301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3711591200831606042568601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272474216251 : Int) * (-272474216251 : Int) * (3711591200831606042568601 : Int) = (74242198521596712495001 : Int) * 1926549039301 * 1926549039301 := rfl
  have hBridge8 : (q11EdgeS000G015082F02LogY * q11EdgeS000G015082F02LogY) = N3.frac (74242198521596712495001) (3711591200831606042568601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082F02LogY ^ 2) = (q11EdgeS000G015082F02LogY * q11EdgeS000G015082F02LogY) := pow_two q11EdgeS000G015082F02LogY
  have hBridge10 : (q11EdgeS000G015082F02LogY ^ 2) = N3.frac (74242198521596712495001) (3711591200831606042568601) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3711591200831606042568601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3711591200831606042568601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (74242198521596712495001 : Int) * (3711591200831606042568601 : Int) = (74242198521596712495001 : Int) * 1 * 3711591200831606042568601 := rfl
  have hBridge15 : (q11EdgeS000G015082F02LogP0 * (q11EdgeS000G015082F02LogY ^ 2)) = N3.frac (74242198521596712495001) (3711591200831606042568601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3711591200831606042568601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3711591200831606042568601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (74242198521596712495001 : Int) * 3711591200831606042568601 = (74242198521596712495001 : Int) * 3711591200831606042568601 := rfl
  have hBridge19 : (q11EdgeS000G015082F02LogP0 * (q11EdgeS000G015082F02LogY ^ 2)) = q11EdgeS000G015082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082F02LogY ^ 2) 0 q11EdgeS000G015082F02LogP0 q11EdgeS000G015082F02LogP1 q11EdgeS000G015082F02LogP0_exact hBridge19
theorem q11EdgeS000G015082F02LogP2_exact : (q11EdgeS000G015082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G015082F02LogP2 := by
  have hBridge1 : q11EdgeS000G015082F02LogP2 = N3.frac (5511904041320177082469006989988732318449990001) (13775909242090603339620458345859009818497791097201) := rfl
  have hBridge2 : q11EdgeS000G015082F02LogP1 = N3.frac (74242198521596712495001) (3711591200831606042568601) := rfl
  have hBridge3 : q11EdgeS000G015082F02LogY = N3.frac (-272474216251) (1926549039301) := rfl
  have hInt4 : (1926549039301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926549039301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3711591200831606042568601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272474216251 : Int) * (-272474216251 : Int) * (3711591200831606042568601 : Int) = (74242198521596712495001 : Int) * 1926549039301 * 1926549039301 := rfl
  have hBridge8 : (q11EdgeS000G015082F02LogY * q11EdgeS000G015082F02LogY) = N3.frac (74242198521596712495001) (3711591200831606042568601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082F02LogY ^ 2) = (q11EdgeS000G015082F02LogY * q11EdgeS000G015082F02LogY) := pow_two q11EdgeS000G015082F02LogY
  have hBridge10 : (q11EdgeS000G015082F02LogY ^ 2) = N3.frac (74242198521596712495001) (3711591200831606042568601) := hBridge9.trans hBridge8
  have hInt11 : (3711591200831606042568601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3711591200831606042568601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13775909242090603339620458345859009818497791097201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74242198521596712495001 : Int) * (74242198521596712495001 : Int) * (13775909242090603339620458345859009818497791097201 : Int) = (5511904041320177082469006989988732318449990001 : Int) * 3711591200831606042568601 * 3711591200831606042568601 := rfl
  have hBridge15 : (q11EdgeS000G015082F02LogP1 * (q11EdgeS000G015082F02LogY ^ 2)) = N3.frac (5511904041320177082469006989988732318449990001) (13775909242090603339620458345859009818497791097201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13775909242090603339620458345859009818497791097201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13775909242090603339620458345859009818497791097201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5511904041320177082469006989988732318449990001 : Int) * 13775909242090603339620458345859009818497791097201 = (5511904041320177082469006989988732318449990001 : Int) * 13775909242090603339620458345859009818497791097201 := rfl
  have hBridge19 : (q11EdgeS000G015082F02LogP1 * (q11EdgeS000G015082F02LogY ^ 2)) = q11EdgeS000G015082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082F02LogY ^ 2) 1 q11EdgeS000G015082F02LogP1 q11EdgeS000G015082F02LogP2 q11EdgeS000G015082F02LogP1_exact hBridge19
theorem q11EdgeS000G015082F02LogP3_exact : (q11EdgeS000G015082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G015082F02LogP3 := by
  have hBridge1 : q11EdgeS000G015082F02LogP3 = N3.frac (409215874067683795892240863645243346437743834155326405319540212485001) (51130543526398282325625086756072567579787209136923441513093823404101585801) := rfl
  have hBridge2 : q11EdgeS000G015082F02LogP2 = N3.frac (5511904041320177082469006989988732318449990001) (13775909242090603339620458345859009818497791097201) := rfl
  have hBridge3 : q11EdgeS000G015082F02LogY = N3.frac (-272474216251) (1926549039301) := rfl
  have hInt4 : (1926549039301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926549039301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3711591200831606042568601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272474216251 : Int) * (-272474216251 : Int) * (3711591200831606042568601 : Int) = (74242198521596712495001 : Int) * 1926549039301 * 1926549039301 := rfl
  have hBridge8 : (q11EdgeS000G015082F02LogY * q11EdgeS000G015082F02LogY) = N3.frac (74242198521596712495001) (3711591200831606042568601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082F02LogY ^ 2) = (q11EdgeS000G015082F02LogY * q11EdgeS000G015082F02LogY) := pow_two q11EdgeS000G015082F02LogY
  have hBridge10 : (q11EdgeS000G015082F02LogY ^ 2) = N3.frac (74242198521596712495001) (3711591200831606042568601) := hBridge9.trans hBridge8
  have hInt11 : (13775909242090603339620458345859009818497791097201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3711591200831606042568601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (51130543526398282325625086756072567579787209136923441513093823404101585801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5511904041320177082469006989988732318449990001 : Int) * (74242198521596712495001 : Int) * (51130543526398282325625086756072567579787209136923441513093823404101585801 : Int) = (409215874067683795892240863645243346437743834155326405319540212485001 : Int) * 13775909242090603339620458345859009818497791097201 * 3711591200831606042568601 := rfl
  have hBridge15 : (q11EdgeS000G015082F02LogP2 * (q11EdgeS000G015082F02LogY ^ 2)) = N3.frac (409215874067683795892240863645243346437743834155326405319540212485001) (51130543526398282325625086756072567579787209136923441513093823404101585801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (51130543526398282325625086756072567579787209136923441513093823404101585801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (51130543526398282325625086756072567579787209136923441513093823404101585801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (409215874067683795892240863645243346437743834155326405319540212485001 : Int) * 51130543526398282325625086756072567579787209136923441513093823404101585801 = (409215874067683795892240863645243346437743834155326405319540212485001 : Int) * 51130543526398282325625086756072567579787209136923441513093823404101585801 := rfl
  have hBridge19 : (q11EdgeS000G015082F02LogP2 * (q11EdgeS000G015082F02LogY ^ 2)) = q11EdgeS000G015082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082F02LogY ^ 2) 2 q11EdgeS000G015082F02LogP2 q11EdgeS000G015082F02LogP3 q11EdgeS000G015082F02LogP2_exact hBridge19
theorem q11EdgeS000G015082F02LogP4_exact : (q11EdgeS000G015082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G015082F02LogP4 := by
  have hBridge1 : q11EdgeS000G015082F02LogP4 = N3.frac (30381086160721700390495533134890645724267956095702104062082743676445726415733595636999980001) (189775675446317301331275282763140711692300380649558618784731445877203741188555098615288575430034401) := rfl
  have hBridge2 : q11EdgeS000G015082F02LogP3 = N3.frac (409215874067683795892240863645243346437743834155326405319540212485001) (51130543526398282325625086756072567579787209136923441513093823404101585801) := rfl
  have hBridge3 : q11EdgeS000G015082F02LogY = N3.frac (-272474216251) (1926549039301) := rfl
  have hInt4 : (1926549039301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926549039301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3711591200831606042568601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272474216251 : Int) * (-272474216251 : Int) * (3711591200831606042568601 : Int) = (74242198521596712495001 : Int) * 1926549039301 * 1926549039301 := rfl
  have hBridge8 : (q11EdgeS000G015082F02LogY * q11EdgeS000G015082F02LogY) = N3.frac (74242198521596712495001) (3711591200831606042568601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082F02LogY ^ 2) = (q11EdgeS000G015082F02LogY * q11EdgeS000G015082F02LogY) := pow_two q11EdgeS000G015082F02LogY
  have hBridge10 : (q11EdgeS000G015082F02LogY ^ 2) = N3.frac (74242198521596712495001) (3711591200831606042568601) := hBridge9.trans hBridge8
  have hInt11 : (51130543526398282325625086756072567579787209136923441513093823404101585801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3711591200831606042568601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (189775675446317301331275282763140711692300380649558618784731445877203741188555098615288575430034401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (409215874067683795892240863645243346437743834155326405319540212485001 : Int) * (74242198521596712495001 : Int) * (189775675446317301331275282763140711692300380649558618784731445877203741188555098615288575430034401 : Int) = (30381086160721700390495533134890645724267956095702104062082743676445726415733595636999980001 : Int) * 51130543526398282325625086756072567579787209136923441513093823404101585801 * 3711591200831606042568601 := rfl
  have hBridge15 : (q11EdgeS000G015082F02LogP3 * (q11EdgeS000G015082F02LogY ^ 2)) = N3.frac (30381086160721700390495533134890645724267956095702104062082743676445726415733595636999980001) (189775675446317301331275282763140711692300380649558618784731445877203741188555098615288575430034401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (189775675446317301331275282763140711692300380649558618784731445877203741188555098615288575430034401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (189775675446317301331275282763140711692300380649558618784731445877203741188555098615288575430034401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30381086160721700390495533134890645724267956095702104062082743676445726415733595636999980001 : Int) * 189775675446317301331275282763140711692300380649558618784731445877203741188555098615288575430034401 = (30381086160721700390495533134890645724267956095702104062082743676445726415733595636999980001 : Int) * 189775675446317301331275282763140711692300380649558618784731445877203741188555098615288575430034401 := rfl
  have hBridge19 : (q11EdgeS000G015082F02LogP3 * (q11EdgeS000G015082F02LogY ^ 2)) = q11EdgeS000G015082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082F02LogY ^ 2) 3 q11EdgeS000G015082F02LogP3 q11EdgeS000G015082F02LogP4 q11EdgeS000G015082F02LogP3_exact hBridge19
theorem q11EdgeS000G015082F02LogP5_exact : (q11EdgeS000G015082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G015082F02LogP5 := by
  have hBridge1 : q11EdgeS000G015082F02LogP5 = N3.frac (2255558630046034966747657190491100577050647688151451589430688694002771743218626870016588214941562884497983812475001) (704369727118425966462604777551859382444229928369453666601590449633382734341014350830267867728585328977812255417543832443001) := rfl
  have hBridge2 : q11EdgeS000G015082F02LogP4 = N3.frac (30381086160721700390495533134890645724267956095702104062082743676445726415733595636999980001) (189775675446317301331275282763140711692300380649558618784731445877203741188555098615288575430034401) := rfl
  have hBridge3 : q11EdgeS000G015082F02LogY = N3.frac (-272474216251) (1926549039301) := rfl
  have hInt4 : (1926549039301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926549039301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3711591200831606042568601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272474216251 : Int) * (-272474216251 : Int) * (3711591200831606042568601 : Int) = (74242198521596712495001 : Int) * 1926549039301 * 1926549039301 := rfl
  have hBridge8 : (q11EdgeS000G015082F02LogY * q11EdgeS000G015082F02LogY) = N3.frac (74242198521596712495001) (3711591200831606042568601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082F02LogY ^ 2) = (q11EdgeS000G015082F02LogY * q11EdgeS000G015082F02LogY) := pow_two q11EdgeS000G015082F02LogY
  have hBridge10 : (q11EdgeS000G015082F02LogY ^ 2) = N3.frac (74242198521596712495001) (3711591200831606042568601) := hBridge9.trans hBridge8
  have hInt11 : (189775675446317301331275282763140711692300380649558618784731445877203741188555098615288575430034401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3711591200831606042568601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (704369727118425966462604777551859382444229928369453666601590449633382734341014350830267867728585328977812255417543832443001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30381086160721700390495533134890645724267956095702104062082743676445726415733595636999980001 : Int) * (74242198521596712495001 : Int) * (704369727118425966462604777551859382444229928369453666601590449633382734341014350830267867728585328977812255417543832443001 : Int) = (2255558630046034966747657190491100577050647688151451589430688694002771743218626870016588214941562884497983812475001 : Int) * 189775675446317301331275282763140711692300380649558618784731445877203741188555098615288575430034401 * 3711591200831606042568601 := rfl
  have hBridge15 : (q11EdgeS000G015082F02LogP4 * (q11EdgeS000G015082F02LogY ^ 2)) = N3.frac (2255558630046034966747657190491100577050647688151451589430688694002771743218626870016588214941562884497983812475001) (704369727118425966462604777551859382444229928369453666601590449633382734341014350830267867728585328977812255417543832443001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (704369727118425966462604777551859382444229928369453666601590449633382734341014350830267867728585328977812255417543832443001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (704369727118425966462604777551859382444229928369453666601590449633382734341014350830267867728585328977812255417543832443001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2255558630046034966747657190491100577050647688151451589430688694002771743218626870016588214941562884497983812475001 : Int) * 704369727118425966462604777551859382444229928369453666601590449633382734341014350830267867728585328977812255417543832443001 = (2255558630046034966747657190491100577050647688151451589430688694002771743218626870016588214941562884497983812475001 : Int) * 704369727118425966462604777551859382444229928369453666601590449633382734341014350830267867728585328977812255417543832443001 := rfl
  have hBridge19 : (q11EdgeS000G015082F02LogP4 * (q11EdgeS000G015082F02LogY ^ 2)) = q11EdgeS000G015082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082F02LogY ^ 2) 4 q11EdgeS000G015082F02LogP4 q11EdgeS000G015082F02LogP5 q11EdgeS000G015082F02LogP4_exact hBridge19
theorem q11EdgeS000G015082F02LogP6_exact : (q11EdgeS000G015082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G015082F02LogP6 := by
  have hBridge1 : q11EdgeS000G015082F02LogP6 = N3.frac (167457631588978443387943005896588685117681224893188091240774060653393055216042647741301893758625387756900100486236590897769588955649970001) (2614332481304909296248178635888694450544234062808469710952633477749042532019995361643794390192374871661142478008755716298706723293306092882964811601) := rfl
  have hBridge2 : q11EdgeS000G015082F02LogP5 = N3.frac (2255558630046034966747657190491100577050647688151451589430688694002771743218626870016588214941562884497983812475001) (704369727118425966462604777551859382444229928369453666601590449633382734341014350830267867728585328977812255417543832443001) := rfl
  have hBridge3 : q11EdgeS000G015082F02LogY = N3.frac (-272474216251) (1926549039301) := rfl
  have hInt4 : (1926549039301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926549039301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3711591200831606042568601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272474216251 : Int) * (-272474216251 : Int) * (3711591200831606042568601 : Int) = (74242198521596712495001 : Int) * 1926549039301 * 1926549039301 := rfl
  have hBridge8 : (q11EdgeS000G015082F02LogY * q11EdgeS000G015082F02LogY) = N3.frac (74242198521596712495001) (3711591200831606042568601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082F02LogY ^ 2) = (q11EdgeS000G015082F02LogY * q11EdgeS000G015082F02LogY) := pow_two q11EdgeS000G015082F02LogY
  have hBridge10 : (q11EdgeS000G015082F02LogY ^ 2) = N3.frac (74242198521596712495001) (3711591200831606042568601) := hBridge9.trans hBridge8
  have hInt11 : (704369727118425966462604777551859382444229928369453666601590449633382734341014350830267867728585328977812255417543832443001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3711591200831606042568601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2614332481304909296248178635888694450544234062808469710952633477749042532019995361643794390192374871661142478008755716298706723293306092882964811601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2255558630046034966747657190491100577050647688151451589430688694002771743218626870016588214941562884497983812475001 : Int) * (74242198521596712495001 : Int) * (2614332481304909296248178635888694450544234062808469710952633477749042532019995361643794390192374871661142478008755716298706723293306092882964811601 : Int) = (167457631588978443387943005896588685117681224893188091240774060653393055216042647741301893758625387756900100486236590897769588955649970001 : Int) * 704369727118425966462604777551859382444229928369453666601590449633382734341014350830267867728585328977812255417543832443001 * 3711591200831606042568601 := rfl
  have hBridge15 : (q11EdgeS000G015082F02LogP5 * (q11EdgeS000G015082F02LogY ^ 2)) = N3.frac (167457631588978443387943005896588685117681224893188091240774060653393055216042647741301893758625387756900100486236590897769588955649970001) (2614332481304909296248178635888694450544234062808469710952633477749042532019995361643794390192374871661142478008755716298706723293306092882964811601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2614332481304909296248178635888694450544234062808469710952633477749042532019995361643794390192374871661142478008755716298706723293306092882964811601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2614332481304909296248178635888694450544234062808469710952633477749042532019995361643794390192374871661142478008755716298706723293306092882964811601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (167457631588978443387943005896588685117681224893188091240774060653393055216042647741301893758625387756900100486236590897769588955649970001 : Int) * 2614332481304909296248178635888694450544234062808469710952633477749042532019995361643794390192374871661142478008755716298706723293306092882964811601 = (167457631588978443387943005896588685117681224893188091240774060653393055216042647741301893758625387756900100486236590897769588955649970001 : Int) * 2614332481304909296248178635888694450544234062808469710952633477749042532019995361643794390192374871661142478008755716298706723293306092882964811601 := rfl
  have hBridge19 : (q11EdgeS000G015082F02LogP5 * (q11EdgeS000G015082F02LogY ^ 2)) = q11EdgeS000G015082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082F02LogY ^ 2) 5 q11EdgeS000G015082F02LogP5 q11EdgeS000G015082F02LogP6 q11EdgeS000G015082F02LogP5_exact hBridge19
def q11EdgeS000G015082F02LogPositive : QI := ⟨((1748753699591 : Rat) / 549755813888), ((3497507399225 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G015082F02LogPositive_exact : logPos q11EdgeS000G015082F02LogArgument q11EdgeS000G015082F02LogK = q11EdgeS000G015082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G015082F02LogArgument q11EdgeS000G015082F02LogK q11EdgeS000G015082F02LogDown q11EdgeS000G015082F02LogUp q11EdgeS000G015082F02LogY q11EdgeS000G015082F02LogH0 q11EdgeS000G015082F02LogP6 q11EdgeS000G015082F02LogPositive
    q11EdgeS000G015082F02LogDown_exact q11EdgeS000G015082F02LogUp_exact q11EdgeS000G015082F02LogY_exact q11EdgeS000G015082F02LogH0_exact q11EdgeS000G015082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082F02LogDown = N3.frac (827037411525) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G015082F02LogUp = N3.frac (413518705763) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G015082F02LogY = N3.frac (-272474216251) (1926549039301) := rfl
  have hBridge7 : q11EdgeS000G015082F02LogH0 = N3.frac (2457112459624721632521541823367379283793723809319730288618900115555092515258941945884332016766175454890224385287707808178512908) (2440641104465345973792925554217192760169256701800156954774510907979671174491614725626878161679548164908119465021789379414998465) := rfl
  have hBridge8 : q11EdgeS000G015082F02LogP6 = N3.frac (167457631588978443387943005896588685117681224893188091240774060653393055216042647741301893758625387756900100486236590897769588955649970001) (2614332481304909296248178635888694450544234062808469710952633477749042532019995361643794390192374871661142478008755716298706723293306092882964811601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (827037411525 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 827037411524 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G015082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1926549039301 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1926549039300 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-272474216251 : Int) * 1 < (0 : Int) * 1926549039301 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 272474216250 rfl
  have hBridge16 : q11EdgeS000G015082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G015082F02LogY) = N3.frac (272474216251) (1926549039301) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-272474216251) (1926549039301))
  have hInt18 : (1926549039301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2440641104465345973792925554217192760169256701800156954774510907979671174491614725626878161679548164908119465021789379414998465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4702014775086243867057349049587345701201213997008348218511847694850380716054702686736686827367510469723495076272266401943930278136139672965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-272474216251 : Int) * (2457112459624721632521541823367379283793723809319730288618900115555092515258941945884332016766175454890224385287707808178512908 : Int) * (4702014775086243867057349049587345701201213997008348218511847694850380716054702686736686827367510469723495076272266401943930278136139672965 : Int) = (-669499791676812908405352341196144147991548600897151679862140834211527166906976465024342221369029848597967294622796440177733352505986867908 : Int) * 1926549039301 * 2440641104465345973792925554217192760169256701800156954774510907979671174491614725626878161679548164908119465021789379414998465 := rfl
  have hBridge22 : (q11EdgeS000G015082F02LogY * q11EdgeS000G015082F02LogH0) = N3.frac (-669499791676812908405352341196144147991548600897151679862140834211527166906976465024342221369029848597967294622796440177733352505986867908) (4702014775086243867057349049587345701201213997008348218511847694850380716054702686736686827367510469723495076272266401943930278136139672965) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4702014775086243867057349049587345701201213997008348218511847694850380716054702686736686827367510469723495076272266401943930278136139672965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4702014775086243867057349049587345701201213997008348218511847694850380716054702686736686827367510469723495076272266401943930278136139672965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-669499791676812908405352341196144147991548600897151679862140834211527166906976465024342221369029848597967294622796440177733352505986867908 : Int) * (4702014775086243867057349049587345701201213997008348218511847694850380716054702686736686827367510469723495076272266401943930278136139672965 : Int) = (-1338999583353625816810704682392288295983097201794303359724281668423054333813952930048684442738059697195934589245592880355466705011973735816 : Int) * 1 * 4702014775086243867057349049587345701201213997008348218511847694850380716054702686736686827367510469723495076272266401943930278136139672965 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G015082F02LogY * q11EdgeS000G015082F02LogH0)) = N3.frac (-1338999583353625816810704682392288295983097201794303359724281668423054333813952930048684442738059697195934589245592880355466705011973735816) (4702014775086243867057349049587345701201213997008348218511847694850380716054702686736686827367510469723495076272266401943930278136139672965) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1926549039301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2614332481304909296248178635888694450544234062808469710952633477749042532019995361643794390192374871661142478008755716298706723293306092882964811601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5036639730271372547541872554642396974063124190308537415601753184073388450035710594897328146593492945574427211019850844701665545309468492087805731218495009730901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (272474216251 : Int) * (167457631588978443387943005896588685117681224893188091240774060653393055216042647741301893758625387756900100486236590897769588955649970001 : Int) * (5036639730271372547541872554642396974063124190308537415601753184073388450035710594897328146593492945574427211019850844701665545309468492087805731218495009730901 : Int) = (45627886922455601131863743674730073531954819455229096349556590311104009683837587925102108904263521100172325797290459117427889214673151174314136686251 : Int) * 1926549039301 * 2614332481304909296248178635888694450544234062808469710952633477749042532019995361643794390192374871661142478008755716298706723293306092882964811601 := rfl
  have hBridge32 : ((-q11EdgeS000G015082F02LogY) * q11EdgeS000G015082F02LogP6) = N3.frac (45627886922455601131863743674730073531954819455229096349556590311104009683837587925102108904263521100172325797290459117427889214673151174314136686251) (5036639730271372547541872554642396974063124190308537415601753184073388450035710594897328146593492945574427211019850844701665545309468492087805731218495009730901) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1926549039301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1926549039301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3711591200831606042568601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-272474216251 : Int) * (-272474216251 : Int) * (3711591200831606042568601 : Int) = (74242198521596712495001 : Int) * 1926549039301 * 1926549039301 := rfl
  have hBridge37 : (q11EdgeS000G015082F02LogY * q11EdgeS000G015082F02LogY) = N3.frac (74242198521596712495001) (3711591200831606042568601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G015082F02LogY ^ 2) = (q11EdgeS000G015082F02LogY * q11EdgeS000G015082F02LogY) := pow_two q11EdgeS000G015082F02LogY
  have hBridge39 : (q11EdgeS000G015082F02LogY ^ 2) = N3.frac (74242198521596712495001) (3711591200831606042568601) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3711591200831606042568601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3711591200831606042568601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3711591200831606042568601 - (74242198521596712495001 : Int) * 1) * (3711591200831606042568601 : Int) = (3637349002310009330073600 : Int) * 1 * 3711591200831606042568601 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G015082F02LogY ^ 2)) = N3.frac (3637349002310009330073600) (3711591200831606042568601) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5036639730271372547541872554642396974063124190308537415601753184073388450035710594897328146593492945574427211019850844701665545309468492087805731218495009730901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3711591200831606042568601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4935892857433440705394033097596417257473984600451412285217932618714977999043780998954814751018131827356177133221372825920346060490002132717639454026874067353600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3637349002310009330073600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (45627886922455601131863743674730073531954819455229096349556590311104009683837587925102108904263521100172325797290459117427889214673151174314136686251 : Int) * 3711591200831606042568601 * (4935892857433440705394033097596417257473984600451412285217932618714977999043780998954814751018131827356177133221372825920346060490002132717639454026874067353600 : Int) = (45627886922455601131863743674730073531954819455229096349556590311104009683837587925102108904263521100172325797290459117427889214673151174314136686251 : Int) * 5036639730271372547541872554642396974063124190308537415601753184073388450035710594897328146593492945574427211019850844701665545309468492087805731218495009730901 * (3637349002310009330073600 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G015082F02LogY) * q11EdgeS000G015082F02LogP6) / ((1 : Rat) - (q11EdgeS000G015082F02LogY ^ 2))) = N3.frac (45627886922455601131863743674730073531954819455229096349556590311104009683837587925102108904263521100172325797290459117427889214673151174314136686251) (4935892857433440705394033097596417257473984600451412285217932618714977999043780998954814751018131827356177133221372825920346060490002132717639454026874067353600) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4935892857433440705394033097596417257473984600451412285217932618714977999043780998954814751018131827356177133221372825920346060490002132717639454026874067353600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2467946428716720352697016548798208628736992300225706142608966309357488999521890499477407375509065913678088566610686412960173030245001066358819727013437033676800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (45627886922455601131863743674730073531954819455229096349556590311104009683837587925102108904263521100172325797290459117427889214673151174314136686251 : Int) * (2467946428716720352697016548798208628736992300225706142608966309357488999521890499477407375509065913678088566610686412960173030245001066358819727013437033676800 : Int) = (45627886922455601131863743674730073531954819455229096349556590311104009683837587925102108904263521100172325797290459117427889214673151174314136686251 : Int) * 1 * 4935892857433440705394033097596417257473984600451412285217932618714977999043780998954814751018131827356177133221372825920346060490002132717639454026874067353600 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G015082F02LogY) * q11EdgeS000G015082F02LogP6) / ((1 : Rat) - (q11EdgeS000G015082F02LogY ^ 2)))) = N3.frac (45627886922455601131863743674730073531954819455229096349556590311104009683837587925102108904263521100172325797290459117427889214673151174314136686251) (2467946428716720352697016548798208628736992300225706142608966309357488999521890499477407375509065913678088566610686412960173030245001066358819727013437033676800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS000G015082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G015082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G015082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G015082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((413518705763 : Int) * 1099511627776 - (827037411525 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G015082F02LogUp - q11EdgeS000G015082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (827037411525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (827037411525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (827037411525 : Int) = (1 : Int) * 1099511627776 * (827037411525 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G015082F02LogUp - q11EdgeS000G015082F02LogDown) / q11EdgeS000G015082F02LogDown) = N3.frac (1) (827037411525) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (4702014775086243867057349049587345701201213997008348218511847694850380716054702686736686827367510469723495076272266401943930278136139672965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2467946428716720352697016548798208628736992300225706142608966309357488999521890499477407375509065913678088566610686412960173030245001066358819727013437033676800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (21114652779020829684185586028606896045860934124153263664543378424502961440353952051084485323799786150356979958780317088659258147651675789958790997781627954790400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1338999583353625816810704682392288295983097201794303359724281668423054333813952930048684442738059697195934589245592880355466705011973735816 : Int) * 2467946428716720352697016548798208628736992300225706142608966309357488999521890499477407375509065913678088566610686412960173030245001066358819727013437033676800 - (45627886922455601131863743674730073531954819455229096349556590311104009683837587925102108904263521100172325797290459117427889214673151174314136686251 : Int) * 4702014775086243867057349049587345701201213997008348218511847694850380716054702686736686827367510469723495076272266401943930278136139672965) * (21114652779020829684185586028606896045860934124153263664543378424502961440353952051084485323799786150356979958780317088659258147651675789958790997781627954790400 : Int) = (-6012850369038309009919451700166850253197336520766151737087139871512164244173737891693517709866421813388683339613786627757972032671049838679575509354065922804663 : Int) * 4702014775086243867057349049587345701201213997008348218511847694850380716054702686736686827367510469723495076272266401943930278136139672965 * 2467946428716720352697016548798208628736992300225706142608966309357488999521890499477407375509065913678088566610686412960173030245001066358819727013437033676800 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G015082F02LogY * q11EdgeS000G015082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G015082F02LogY) * q11EdgeS000G015082F02LogP6) / ((1 : Rat) - (q11EdgeS000G015082F02LogY ^ 2))))) = N3.frac (-6012850369038309009919451700166850253197336520766151737087139871512164244173737891693517709866421813388683339613786627757972032671049838679575509354065922804663) (21114652779020829684185586028606896045860934124153263664543378424502961440353952051084485323799786150356979958780317088659258147651675789958790997781627954790400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G015082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (21114652779020829684185586028606896045860934124153263664543378424502961440353952051084485323799786150356979958780317088659258147651675789958790997781627954790400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (80546008220752066361181587328364929374164330002415709169553292940151067506233032421434346480559486962726516566392200808178932753187850150904811850668441600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-6012850369038309009919451700166850253197336520766151737087139871512164244173737891693517709866421813388683339613786627757972032671049838679575509354065922804663 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 21114652779020829684185586028606896045860934124153263664543378424502961440353952051084485323799786150356979958780317088659258147651675789958790997781627954790400) * (80546008220752066361181587328364929374164330002415709169553292940151067506233032421434346480559486962726516566392200808178932753187850150904811850668441600000000000000000000 : Int) = (256213988656479649323482067416043388987387666245058609576395681077723752958720497243452779258979954091806920508239863052049501753640244551025182086905510235658044372846363361 : Int) * 21114652779020829684185586028606896045860934124153263664543378424502961440353952051084485323799786150356979958780317088659258147651675789958790997781627954790400 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G015082F02LogY * q11EdgeS000G015082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G015082F02LogY) * q11EdgeS000G015082F02LogP6) / ((1 : Rat) - (q11EdgeS000G015082F02LogY ^ 2))))) + ((q11EdgeS000G015082F02LogK : Rat) * L2.lo)) = N3.frac (256213988656479649323482067416043388987387666245058609576395681077723752958720497243452779258979954091806920508239863052049501753640244551025182086905510235658044372846363361) (80546008220752066361181587328364929374164330002415709169553292940151067506233032421434346480559486962726516566392200808178932753187850150904811850668441600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (4702014775086243867057349049587345701201213997008348218511847694850380716054702686736686827367510469723495076272266401943930278136139672965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2467946428716720352697016548798208628736992300225706142608966309357488999521890499477407375509065913678088566610686412960173030245001066358819727013437033676800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (190031875011187467157670274257462064412748407117379372980890405820526652963185568459760367914198075353212819629022853797933323328865082109629118980034651593113600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1338999583353625816810704682392288295983097201794303359724281668423054333813952930048684442738059697195934589245592880355466705011973735816 : Int) * 2467946428716720352697016548798208628736992300225706142608966309357488999521890499477407375509065913678088566610686412960173030245001066358819727013437033676800 + (45627886922455601131863743674730073531954819455229096349556590311104009683837587925102108904263521100172325797290459117427889214673151174314136686251 : Int) * 4702014775086243867057349049587345701201213997008348218511847694850380716054702686736686827367510469723495076272266401943930278136139672965) * (190031875011187467157670274257462064412748407117379372980890405820526652963185568459760367914198075353212819629022853797933323328865082109629118980034651593113600 : Int) = (-54115653314318086503216902727194635752867597362974323437678978005777763289653623533930670848332071549241567807097541477039017589955553609056514303342216255559313 : Int) * 4702014775086243867057349049587345701201213997008348218511847694850380716054702686736686827367510469723495076272266401943930278136139672965 * 2467946428716720352697016548798208628736992300225706142608966309357488999521890499477407375509065913678088566610686412960173030245001066358819727013437033676800 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G015082F02LogY * q11EdgeS000G015082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G015082F02LogY) * q11EdgeS000G015082F02LogP6) / ((1 : Rat) - (q11EdgeS000G015082F02LogY ^ 2))))) = N3.frac (-54115653314318086503216902727194635752867597362974323437678978005777763289653623533930670848332071549241567807097541477039017589955553609056514303342216255559313) (190031875011187467157670274257462064412748407117379372980890405820526652963185568459760367914198075353212819629022853797933323328865082109629118980034651593113600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (190031875011187467157670274257462064412748407117379372980890405820526652963185568459760367914198075353212819629022853797933323328865082109629118980034651593113600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (827037411525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (190031875011187467157670274257462064412748407117379372980890405820526652963185568459760367914198075353212819629022853797933323328865082109629118980034651593113600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-54115653314318086503216902727194635752867597362974323437678978005777763289653623533930670848332071549241567807097541477039017589955553609056514303342216255559313 : Int) * 827037411525 + (1 : Int) * 190031875011187467157670274257462064412748407117379372980890405820526652963185568459760367914198075353212819629022853797933323328865082109629118980034651593113600) * (190031875011187467157670274257462064412748407117379372980890405820526652963185568459760367914198075353212819629022853797933323328865082109629118980034651593113600 : Int) = (-54115653314088312284586597014970016961905144517951257530107512932711230338751119736869220776876357098616857205251212479885949105254838699243335665335343391102609 : Int) * 190031875011187467157670274257462064412748407117379372980890405820526652963185568459760367914198075353212819629022853797933323328865082109629118980034651593113600 * 827037411525 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G015082F02LogY * q11EdgeS000G015082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G015082F02LogY) * q11EdgeS000G015082F02LogP6) / ((1 : Rat) - (q11EdgeS000G015082F02LogY ^ 2))))) + ((q11EdgeS000G015082F02LogUp - q11EdgeS000G015082F02LogDown) / q11EdgeS000G015082F02LogDown)) = N3.frac (-54115653314088312284586597014970016961905144517951257530107512932711230338751119736869220776876357098616857205251212479885949105254838699243335665335343391102609) (190031875011187467157670274257462064412748407117379372980890405820526652963185568459760367914198075353212819629022853797933323328865082109629118980034651593113600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G015082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (190031875011187467157670274257462064412748407117379372980890405820526652963185568459760367914198075353212819629022853797933323328865082109629118980034651593113600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (724914073986768597250634285955284364367478970021741382525979636461359607556097291792909118325035382664538649097529807273610394778690651358143306656015974400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-54115653314088312284586597014970016961905144517951257530107512932711230338751119736869220776876357098616857205251212479885949105254838699243335665335343391102609 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 190031875011187467157670274257462064412748407117379372980890405820526652963185568459760367914198075353212819629022853797933323328865082109629118980034651593113600) * (724914073986768597250634285955284364367478970021741382525979636461359607556097291792909118325035382664538649097529807273610394778690651358143306656015974400000000000000000000 : Int) = (2305925897935998075622301389266926102131069209905751097735948611184823929535730009391648255048109958012252025673874410575676134400505594353172372941602317816294040876690318871 : Int) * 190031875011187467157670274257462064412748407117379372980890405820526652963185568459760367914198075353212819629022853797933323328865082109629118980034651593113600 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G015082F02LogY * q11EdgeS000G015082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G015082F02LogY) * q11EdgeS000G015082F02LogP6) / ((1 : Rat) - (q11EdgeS000G015082F02LogY ^ 2))))) + ((q11EdgeS000G015082F02LogUp - q11EdgeS000G015082F02LogDown) / q11EdgeS000G015082F02LogDown)) + ((q11EdgeS000G015082F02LogK : Rat) * L2.hi)) = N3.frac (2305925897935998075622301389266926102131069209905751097735948611184823929535730009391648255048109958012252025673874410575676134400505594353172372941602317816294040876690318871) (724914073986768597250634285955284364367478970021741382525979636461359607556097291792909118325035382664538649097529807273610394778690651358143306656015974400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (80546008220752066361181587328364929374164330002415709169553292940151067506233032421434346480559486962726516566392200808178932753187850150904811850668441600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3497507399182 : Int) * 80546008220752066361181587328364929374164330002415709169553292940151067506233032421434346480559486962726516566392200808178932753187850150904811850668441600000000000000000000 ≤ (256213988656479649323482067416043388987387666245058609576395681077723752958720497243452779258979954091806920508239863052049501753640244551025182086905510235658044372846363361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12987578530940983703604890951564475625662777081630476972683492596466260056961372444794017594523381447625967427289518788239319027377526059840905291150955697142033415076315136 rfl
  have hInt115 : (256213988656479649323482067416043388987387666245058609576395681077723752958720497243452779258979954091806920508239863052049501753640244551025182086905510235658044372846363361 : Int) * 1099511627776 < ((3497507399182 : Int)+1) * 80546008220752066361181587328364929374164330002415709169553292940151067506233032421434346480559486962726516566392200808178932753187850150904811850668441600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67558429689811082657576696376800453748501552920785232196869800343684807449271659976640328886036105515100549139102682019939613725810324091063906559517485902857966584923684863 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G015082F02LogY * q11EdgeS000G015082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G015082F02LogY) * q11EdgeS000G015082F02LogP6) / ((1 : Rat) - (q11EdgeS000G015082F02LogY ^ 2))))) + ((q11EdgeS000G015082F02LogK : Rat) * L2.lo))) = N3.frac (3497507399182) 1099511627776 := root129_rdn_cert (3497507399182 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (724914073986768597250634285955284364367478970021741382525979636461359607556097291792909118325035382664538649097529807273610394778690651358143306656015974400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3497507399225 : Int)-1) * 724914073986768597250634285955284364367478970021741382525979636461359607556097291792909118325035382664538649097529807273610394778690651358143306656015974400000000000000000000 < (2305925897935998075622301389266926102131069209905751097735948611184823929535730009391648255048109958012252025673874410575676134400505594353172372941602317816294040876690318871 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106333236699506324313206335781379240531647481578567782557435157256088876535529969588008815458052243303165528311165755425006876988589766567782834705782754578454597313700560895 rfl
  have hInt119 : (2305925897935998075622301389266926102131069209905751097735948611184823929535730009391648255048109958012252025673874410575676134400505594353172372941602317816294040876690318871 : Int) * 1099511627776 ≤ (3497507399225 : Int) * 724914073986768597250634285955284364367478970021741382525979636461359607556097291792909118325035382664538649097529807273610394778690651358143306656015974400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 618580837287262272937427950173905123835831488443173599968544479205270731020567322204900302866983139361373120786364051848603517790100884790360471950233219821545402686299439104 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G015082F02LogY * q11EdgeS000G015082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G015082F02LogY) * q11EdgeS000G015082F02LogP6) / ((1 : Rat) - (q11EdgeS000G015082F02LogY ^ 2))))) + ((q11EdgeS000G015082F02LogUp - q11EdgeS000G015082F02LogDown) / q11EdgeS000G015082F02LogDown)) + ((q11EdgeS000G015082F02LogK : Rat) * L2.hi))) = N3.frac (3497507399225) 1099511627776 := root129_rup_cert (3497507399225 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G015082F02LogPositive.lo = N3.frac (1748753699591) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G015082F02LogPositive.hi = N3.frac (3497507399225) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3497507399182 : Int) * 549755813888 = (1748753699591 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G015082F02LogY * q11EdgeS000G015082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G015082F02LogY) * q11EdgeS000G015082F02LogP6) / ((1 : Rat) - (q11EdgeS000G015082F02LogY ^ 2))))) + ((q11EdgeS000G015082F02LogK : Rat) * L2.lo))) = q11EdgeS000G015082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3497507399225 : Int) * 1099511627776 = (3497507399225 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G015082F02LogY * q11EdgeS000G015082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G015082F02LogY) * q11EdgeS000G015082F02LogP6) / ((1 : Rat) - (q11EdgeS000G015082F02LogY ^ 2))))) + ((q11EdgeS000G015082F02LogUp - q11EdgeS000G015082F02LogDown) / q11EdgeS000G015082F02LogDown)) + ((q11EdgeS000G015082F02LogK : Rat) * L2.hi))) = q11EdgeS000G015082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G015082F02LogValue : QI := ⟨((1748753699591 : Rat) / 549755813888), ((3497507399225 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G015082F02LogValue_exact : logI q11EdgeS000G015082F02LogArgument = q11EdgeS000G015082F02LogValue := by
  refine q11LogI082_exact q11EdgeS000G015082F02LogArgument q11EdgeS000G015082F02LogK q11EdgeS000G015082F02LogPositive q11EdgeS000G015082F02LogValue q11EdgeS000G015082F02LogK_exact q11EdgeS000G015082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082F02LogArgument = N3.frac (601919037033386732763007855985441127812377241) (25007067809707036093241710360074456025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25007067809707036093241710360074456025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25007067809707036093241710360074456024999999 rfl
  have hInt7 : (0 : Int) * 25007067809707036093241710360074456025000000 < (601919037033386732763007855985441127812377241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 601919037033386732763007855985441127812377240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G015082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G015082F02LogPositive.lo = N3.frac (1748753699591) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G015082F02LogPositive.hi = N3.frac (3497507399225) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G015082F02LogValue.lo = N3.frac (1748753699591) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G015082F02LogValue.hi = N3.frac (3497507399225) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1748753699591 : Int) * 549755813888 = (1748753699591 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G015082F02LogPositive.lo = q11EdgeS000G015082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3497507399225 : Int) * 1099511627776 = (3497507399225 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G015082F02LogPositive.hi = q11EdgeS000G015082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G015082F02AtanMagnitude : Rat := ((24533660676559794805829 : Rat) / 136128030950000000000)
def q11EdgeS000G015082F02AtanReduced : Rat := ((136128030950000000000 : Rat) / 24533660676559794805829)
def q11EdgeS000G015082F02AtanRatio : Rat := ((136128030950000000000 : Rat) / 24533660676559794805829)
def q11EdgeS000G015082F02AtanDown : Rat := ((3050387687 : Rat) / 549755813888)
def q11EdgeS000G015082F02AtanUp : Rat := ((6100775375 : Rat) / 1099511627776)
def q11EdgeS000G015082F02AtanIndex : Nat := 0
theorem q11EdgeS000G015082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G015082F02AtanArgument = q11EdgeS000G015082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G015082F02AtanArgument = N3.frac (24533660676559794805829) (136128030950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (136128030950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136128030949999999999 rfl
  have hInt5 : (0 : Int) * 136128030950000000000 ≤ (24533660676559794805829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24533660676559794805829 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G015082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G015082F02AtanMagnitude = N3.frac (24533660676559794805829) (136128030950000000000) := rfl
  have hInt8 : (136128030950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (136128030950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24533660676559794805829 : Int) * 136128030950000000000 = (24533660676559794805829 : Int) * 136128030950000000000 := rfl
  have hBridge11 : q11EdgeS000G015082F02AtanArgument = q11EdgeS000G015082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G015082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G015082F02AtanMagnitude = q11EdgeS000G015082F02AtanReduced := by
  have hBridge1 : q11EdgeS000G015082F02AtanMagnitude = N3.frac (24533660676559794805829) (136128030950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (136128030950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136128030949999999999 rfl
  have hInt5 : (1 : Int) * 136128030950000000000 < (24533660676559794805829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24397532645609794805828 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G015082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (136128030950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24533660676559794805829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24533660676559794805829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 136128030950000000000 * (24533660676559794805829 : Int) = (136128030950000000000 : Int) * 1 * (24533660676559794805829 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G015082F02AtanMagnitude) = N3.frac (136128030950000000000) (24533660676559794805829) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G015082F02AtanReduced = N3.frac (136128030950000000000) (24533660676559794805829) := rfl
  have hInt14 : (24533660676559794805829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (24533660676559794805829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (136128030950000000000 : Int) * 24533660676559794805829 = (136128030950000000000 : Int) * 24533660676559794805829 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G015082F02AtanMagnitude) = q11EdgeS000G015082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G015082F02AtanIndex_exact : atIdx q11EdgeS000G015082F02AtanReduced = q11EdgeS000G015082F02AtanIndex := by
  have hBridge1 : q11EdgeS000G015082F02AtanReduced = N3.frac (136128030950000000000) (24533660676559794805829) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (24533660676559794805829 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24533660676559794805828 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (136128030950000000000 : Int) * 8 < (1 : Int) * 24533660676559794805829 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23444636428959794805828 rfl
  have hBridge13 : q11EdgeS000G015082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G015082F02AtanIndex]
theorem q11EdgeS000G015082F02AtanRatio_exact : (q11EdgeS000G015082F02AtanReduced - (q11EdgeS000G015082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G015082F02AtanReduced * ((q11EdgeS000G015082F02AtanIndex : Rat) / 4)) = q11EdgeS000G015082F02AtanRatio := by
  have hBridge1 : q11EdgeS000G015082F02AtanReduced = N3.frac (136128030950000000000) (24533660676559794805829) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G015082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G015082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G015082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G015082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (24533660676559794805829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24533660676559794805829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((136128030950000000000 : Int) * 1 - (0 : Int) * 24533660676559794805829) * (24533660676559794805829 : Int) = (136128030950000000000 : Int) * 24533660676559794805829 * 1 := rfl
  have hBridge16 : (q11EdgeS000G015082F02AtanReduced - ((q11EdgeS000G015082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (136128030950000000000) (24533660676559794805829) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (24533660676559794805829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (136128030950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 24533660676559794805829 * 1 := rfl
  have hBridge22 : (q11EdgeS000G015082F02AtanReduced * ((q11EdgeS000G015082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G015082F02AtanReduced * ((q11EdgeS000G015082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (24533660676559794805829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24533660676559794805829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (136128030950000000000 : Int) * 1 * (24533660676559794805829 : Int) = (136128030950000000000 : Int) * 24533660676559794805829 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G015082F02AtanReduced - ((q11EdgeS000G015082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G015082F02AtanReduced * ((q11EdgeS000G015082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (136128030950000000000) (24533660676559794805829) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G015082F02AtanRatio = N3.frac (136128030950000000000) (24533660676559794805829) := rfl
  have hInt35 : (24533660676559794805829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (24533660676559794805829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (136128030950000000000 : Int) * 24533660676559794805829 = (136128030950000000000 : Int) * 24533660676559794805829 := rfl
  have hBridge38 : ((q11EdgeS000G015082F02AtanReduced - ((q11EdgeS000G015082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G015082F02AtanReduced * ((q11EdgeS000G015082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G015082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G015082F02AtanDown_exact : rdn q11EdgeS000G015082F02AtanRatio = q11EdgeS000G015082F02AtanDown := by
  have hBridge1 : q11EdgeS000G015082F02AtanRatio = N3.frac (136128030950000000000) (24533660676559794805829) := rfl
  have hInt2 : 0 < (24533660676559794805829 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (6100775374 : Int) * 24533660676559794805829 ≤ (136128030950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6148032477305325144954 rfl
  have hInt4 : (136128030950000000000 : Int) * 1099511627776 < ((6100775374 : Int)+1) * 24533660676559794805829 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18385628199254469660874 rfl
  have hBridge5 : (rdn q11EdgeS000G015082F02AtanRatio) = N3.frac (6100775374) 1099511627776 := root129_rdn_cert (6100775374 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G015082F02AtanDown = N3.frac (3050387687) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6100775374 : Int) * 549755813888 = (3050387687 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G015082F02AtanRatio) = q11EdgeS000G015082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G015082F02AtanUp_exact : rup q11EdgeS000G015082F02AtanRatio = q11EdgeS000G015082F02AtanUp := by
  have hBridge1 : q11EdgeS000G015082F02AtanRatio = N3.frac (136128030950000000000) (24533660676559794805829) := rfl
  have hInt2 : 0 < (24533660676559794805829 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((6100775375 : Int)-1) * 24533660676559794805829 < (136128030950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6148032477305325144953 rfl
  have hInt4 : (136128030950000000000 : Int) * 1099511627776 ≤ (6100775375 : Int) * 24533660676559794805829 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18385628199254469660875 rfl
  have hBridge5 : (rup q11EdgeS000G015082F02AtanRatio) = N3.frac (6100775375) 1099511627776 := root129_rup_cert (6100775375 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G015082F02AtanUp = N3.frac (6100775375) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6100775375 : Int) * 1099511627776 = (6100775375 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G015082F02AtanRatio) = q11EdgeS000G015082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G015082F02AtanH0 : Rat := ((8737699225037897562687841983009283226657883789982905310018283366706300524085754638509155461354128037198102147460168425397 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS000G015082F02AtanH1 : Rat := ((9636794746299616634605975599311327941860120137983695166468710874565288011162083783870944525986427 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS000G015082F02AtanH2 : Rat := ((19131220161979569275239195871057696424687707063696428505031803680890212437 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G015082F02AtanH3 : Rat := ((9042824845276309306519969837887152294917057840735 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G015082F02AtanH4 : Rat := ((3324462260154861219552263 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G015082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G015082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G015082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G015082F02AtanP1 : Rat := ((9304865041001209969 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G015082F02AtanP2 : Rat := ((86580513431246448877497588922024980961 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G015082F02AtanP3 : Rat := ((805619992658340798952876898556840977152869878045188400209 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G015082F02AtanP4 : Rat := ((7496185306018246732457530479716221173214088563364891644176909652132412483521 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G015082F02AtanP5 : Rat := ((69750992594836141080795092969884050900960790038348626264179663896120169112101422492361273420849 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G015082F02AtanP6 : Rat := ((649023572570825082804793198350606359609660286174755766522101695779110660309945260820443902841972000517448751243681 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G015082F02AtanH6_exact : hsum (-q11EdgeS000G015082F02AtanDown ^ 2) 6 0 = q11EdgeS000G015082F02AtanH6 := by
  have hBridge1 : q11EdgeS000G015082F02AtanDown = N3.frac (3050387687) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3050387687 : Int) * (3050387687 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (9304865041001209969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G015082F02AtanDown * q11EdgeS000G015082F02AtanDown) = N3.frac (9304865041001209969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082F02AtanDown ^ 2) = (q11EdgeS000G015082F02AtanDown * q11EdgeS000G015082F02AtanDown) := pow_two q11EdgeS000G015082F02AtanDown
  have hBridge8 : (q11EdgeS000G015082F02AtanDown ^ 2) = N3.frac (9304865041001209969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082F02AtanDown ^ 2)) = N3.frac (-9304865041001209969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9304865041001209969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G015082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G015082F02AtanH5_exact : hsum (-q11EdgeS000G015082F02AtanDown ^ 2) 5 1 = q11EdgeS000G015082F02AtanH5 := by
  have hBridge1 : q11EdgeS000G015082F02AtanDown = N3.frac (3050387687) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3050387687 : Int) * (3050387687 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (9304865041001209969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G015082F02AtanDown * q11EdgeS000G015082F02AtanDown) = N3.frac (9304865041001209969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082F02AtanDown ^ 2) = (q11EdgeS000G015082F02AtanDown * q11EdgeS000G015082F02AtanDown) := pow_two q11EdgeS000G015082F02AtanDown
  have hBridge8 : (q11EdgeS000G015082F02AtanDown ^ 2) = N3.frac (9304865041001209969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082F02AtanDown ^ 2)) = N3.frac (-9304865041001209969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9304865041001209969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-9304865041001209969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G015082F02AtanDown ^ 2)) * q11EdgeS000G015082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G015082F02AtanDown ^ 2)) * q11EdgeS000G015082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G015082F02AtanDown ^ 2)) * q11EdgeS000G015082F02AtanH6)) = q11EdgeS000G015082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082F02AtanDown ^ 2) 5 0 q11EdgeS000G015082F02AtanH6 q11EdgeS000G015082F02AtanH5 q11EdgeS000G015082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e6d36c5db66a22ba : q11EdgeS000G015082F02AtanH4 = N3.frac (3324462260154861219552263) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G015082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082F02AtanH4_exact : hsum (-q11EdgeS000G015082F02AtanDown ^ 2) 4 2 = q11EdgeS000G015082F02AtanH4 := by
  have hBridge1 : q11EdgeS000G015082F02AtanDown = N3.frac (3050387687) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3050387687 : Int) * (3050387687 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (9304865041001209969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G015082F02AtanDown * q11EdgeS000G015082F02AtanDown) = N3.frac (9304865041001209969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082F02AtanDown ^ 2) = (q11EdgeS000G015082F02AtanDown * q11EdgeS000G015082F02AtanDown) := pow_two q11EdgeS000G015082F02AtanDown
  have hBridge8 : (q11EdgeS000G015082F02AtanDown ^ 2) = N3.frac (9304865041001209969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082F02AtanDown ^ 2)) = N3.frac (-9304865041001209969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9304865041001209969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082F02AtanH4 = N3.frac (3324462260154861219552263) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e6d36c5db66a22ba
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9304865041001209969 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-9304865041001209969 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G015082F02AtanDown ^ 2)) * q11EdgeS000G015082F02AtanH5) = N3.frac (-9304865041001209969) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-9304865041001209969 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324462260154861219552263 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G015082F02AtanDown ^ 2)) * q11EdgeS000G015082F02AtanH5)) = N3.frac (3324462260154861219552263) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324462260154861219552263 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324462260154861219552263 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G015082F02AtanDown ^ 2)) * q11EdgeS000G015082F02AtanH5)) = q11EdgeS000G015082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082F02AtanDown ^ 2) 4 1 q11EdgeS000G015082F02AtanH5 q11EdgeS000G015082F02AtanH4 q11EdgeS000G015082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e8168cc8b6a8433b : q11EdgeS000G015082F02AtanH3 = N3.frac (9042824845276309306519969837887152294917057840735) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G015082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082F02AtanH3_exact : hsum (-q11EdgeS000G015082F02AtanDown ^ 2) 3 3 = q11EdgeS000G015082F02AtanH3 := by
  have hBridge1 : q11EdgeS000G015082F02AtanDown = N3.frac (3050387687) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3050387687 : Int) * (3050387687 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (9304865041001209969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G015082F02AtanDown * q11EdgeS000G015082F02AtanDown) = N3.frac (9304865041001209969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082F02AtanDown ^ 2) = (q11EdgeS000G015082F02AtanDown * q11EdgeS000G015082F02AtanDown) := pow_two q11EdgeS000G015082F02AtanDown
  have hBridge8 : (q11EdgeS000G015082F02AtanDown ^ 2) = N3.frac (9304865041001209969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082F02AtanDown ^ 2)) = N3.frac (-9304865041001209969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9304865041001209969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082F02AtanH3 = N3.frac (9042824845276309306519969837887152294917057840735) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e8168cc8b6a8433b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082F02AtanH4 = N3.frac (3324462260154861219552263) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e6d36c5db66a22ba
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-9304865041001209969 : Int) * (3324462260154861219552263 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-30933672664642837904294934978412743432109847 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G015082F02AtanDown ^ 2)) * q11EdgeS000G015082F02AtanH4) = N3.frac (-30933672664642837904294934978412743432109847) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-30933672664642837904294934978412743432109847 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9042824845276309306519969837887152294917057840735 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G015082F02AtanDown ^ 2)) * q11EdgeS000G015082F02AtanH4)) = N3.frac (9042824845276309306519969837887152294917057840735) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9042824845276309306519969837887152294917057840735 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9042824845276309306519969837887152294917057840735 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G015082F02AtanDown ^ 2)) * q11EdgeS000G015082F02AtanH4)) = q11EdgeS000G015082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082F02AtanDown ^ 2) 3 2 q11EdgeS000G015082F02AtanH4 q11EdgeS000G015082F02AtanH3 q11EdgeS000G015082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_84c49e7288d5e831 : q11EdgeS000G015082F02AtanH2 = N3.frac (19131220161979569275239195871057696424687707063696428505031803680890212437) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G015082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082F02AtanH2_exact : hsum (-q11EdgeS000G015082F02AtanDown ^ 2) 2 4 = q11EdgeS000G015082F02AtanH2 := by
  have hBridge1 : q11EdgeS000G015082F02AtanDown = N3.frac (3050387687) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3050387687 : Int) * (3050387687 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (9304865041001209969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G015082F02AtanDown * q11EdgeS000G015082F02AtanDown) = N3.frac (9304865041001209969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082F02AtanDown ^ 2) = (q11EdgeS000G015082F02AtanDown * q11EdgeS000G015082F02AtanDown) := pow_two q11EdgeS000G015082F02AtanDown
  have hBridge8 : (q11EdgeS000G015082F02AtanDown ^ 2) = N3.frac (9304865041001209969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082F02AtanDown ^ 2)) = N3.frac (-9304865041001209969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9304865041001209969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082F02AtanH2 = N3.frac (19131220161979569275239195871057696424687707063696428505031803680890212437) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_84c49e7288d5e831
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082F02AtanH3 = N3.frac (9042824845276309306519969837887152294917057840735) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e8168cc8b6a8433b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-9304865041001209969 : Int) * (9042824845276309306519969837887152294917057840735 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-84142264774708705989475834843625901353401431976605175742693496287215 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G015082F02AtanDown ^ 2)) * q11EdgeS000G015082F02AtanH3) = N3.frac (-84142264774708705989475834843625901353401431976605175742693496287215) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-84142264774708705989475834843625901353401431976605175742693496287215 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19131220161979569275239195871057696424687707063696428505031803680890212437 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G015082F02AtanDown ^ 2)) * q11EdgeS000G015082F02AtanH3)) = N3.frac (19131220161979569275239195871057696424687707063696428505031803680890212437) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19131220161979569275239195871057696424687707063696428505031803680890212437 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19131220161979569275239195871057696424687707063696428505031803680890212437 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G015082F02AtanDown ^ 2)) * q11EdgeS000G015082F02AtanH3)) = q11EdgeS000G015082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082F02AtanDown ^ 2) 2 3 q11EdgeS000G015082F02AtanH3 q11EdgeS000G015082F02AtanH2 q11EdgeS000G015082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_56cc199420b36b0c : q11EdgeS000G015082F02AtanH1 = N3.frac (9636794746299616634605975599311327941860120137983695166468710874565288011162083783870944525986427) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G015082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082F02AtanH1_exact : hsum (-q11EdgeS000G015082F02AtanDown ^ 2) 1 5 = q11EdgeS000G015082F02AtanH1 := by
  have hBridge1 : q11EdgeS000G015082F02AtanDown = N3.frac (3050387687) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3050387687 : Int) * (3050387687 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (9304865041001209969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G015082F02AtanDown * q11EdgeS000G015082F02AtanDown) = N3.frac (9304865041001209969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082F02AtanDown ^ 2) = (q11EdgeS000G015082F02AtanDown * q11EdgeS000G015082F02AtanDown) := pow_two q11EdgeS000G015082F02AtanDown
  have hBridge8 : (q11EdgeS000G015082F02AtanDown ^ 2) = N3.frac (9304865041001209969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082F02AtanDown ^ 2)) = N3.frac (-9304865041001209969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9304865041001209969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082F02AtanH1 = N3.frac (9636794746299616634605975599311327941860120137983695166468710874565288011162083783870944525986427) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_56cc199420b36b0c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082F02AtanH2 = N3.frac (19131220161979569275239195871057696424687707063696428505031803680890212437) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_84c49e7288d5e831
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-9304865041001209969 : Int) * (19131220161979569275239195871057696424687707063696428505031803680890212437 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-178013421676901199688739070831012695050656242609322940793254476367392262290572677966452184453 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G015082F02AtanDown ^ 2)) * q11EdgeS000G015082F02AtanH2) = N3.frac (-178013421676901199688739070831012695050656242609322940793254476367392262290572677966452184453) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-178013421676901199688739070831012695050656242609322940793254476367392262290572677966452184453 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9636794746299616634605975599311327941860120137983695166468710874565288011162083783870944525986427 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G015082F02AtanDown ^ 2)) * q11EdgeS000G015082F02AtanH2)) = N3.frac (9636794746299616634605975599311327941860120137983695166468710874565288011162083783870944525986427) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9636794746299616634605975599311327941860120137983695166468710874565288011162083783870944525986427 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9636794746299616634605975599311327941860120137983695166468710874565288011162083783870944525986427 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G015082F02AtanDown ^ 2)) * q11EdgeS000G015082F02AtanH2)) = q11EdgeS000G015082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082F02AtanDown ^ 2) 1 4 q11EdgeS000G015082F02AtanH2 q11EdgeS000G015082F02AtanH1 q11EdgeS000G015082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_52c8c11ad29504c1 : q11EdgeS000G015082F02AtanH0 = N3.frac (8737699225037897562687841983009283226657883789982905310018283366706300524085754638509155461354128037198102147460168425397) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G015082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082F02AtanH0_exact : hsum (-q11EdgeS000G015082F02AtanDown ^ 2) 0 6 = q11EdgeS000G015082F02AtanH0 := by
  have hBridge1 : q11EdgeS000G015082F02AtanDown = N3.frac (3050387687) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3050387687 : Int) * (3050387687 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (9304865041001209969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G015082F02AtanDown * q11EdgeS000G015082F02AtanDown) = N3.frac (9304865041001209969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082F02AtanDown ^ 2) = (q11EdgeS000G015082F02AtanDown * q11EdgeS000G015082F02AtanDown) := pow_two q11EdgeS000G015082F02AtanDown
  have hBridge8 : (q11EdgeS000G015082F02AtanDown ^ 2) = N3.frac (9304865041001209969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082F02AtanDown ^ 2)) = N3.frac (-9304865041001209969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9304865041001209969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082F02AtanH0 = N3.frac (8737699225037897562687841983009283226657883789982905310018283366706300524085754638509155461354128037198102147460168425397) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_52c8c11ad29504c1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082F02AtanH1 = N3.frac (9636794746299616634605975599311327941860120137983695166468710874565288011162083783870944525986427) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_56cc199420b36b0c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-9304865041001209969 : Int) * (9636794746299616634605975599311327941860120137983695166468710874565288011162083783870944525986427 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-89669074542147427157949598564570756599190635512143065930178619230735961466786678072223329150855307175675670271090763 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G015082F02AtanDown ^ 2)) * q11EdgeS000G015082F02AtanH1) = N3.frac (-89669074542147427157949598564570756599190635512143065930178619230735961466786678072223329150855307175675670271090763) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-89669074542147427157949598564570756599190635512143065930178619230735961466786678072223329150855307175675670271090763 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8737699225037897562687841983009283226657883789982905310018283366706300524085754638509155461354128037198102147460168425397 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G015082F02AtanDown ^ 2)) * q11EdgeS000G015082F02AtanH1)) = N3.frac (8737699225037897562687841983009283226657883789982905310018283366706300524085754638509155461354128037198102147460168425397) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8737699225037897562687841983009283226657883789982905310018283366706300524085754638509155461354128037198102147460168425397 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8737699225037897562687841983009283226657883789982905310018283366706300524085754638509155461354128037198102147460168425397 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G015082F02AtanDown ^ 2)) * q11EdgeS000G015082F02AtanH1)) = q11EdgeS000G015082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082F02AtanDown ^ 2) 0 5 q11EdgeS000G015082F02AtanH1 q11EdgeS000G015082F02AtanH0 q11EdgeS000G015082F02AtanH1_exact hBridge33
theorem q11EdgeS000G015082F02AtanP0_exact : (q11EdgeS000G015082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G015082F02AtanP0 := by
  have hBridge1 : q11EdgeS000G015082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G015082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_53c0f80278e5f065 : q11EdgeS000G015082F02AtanP1 = N3.frac (9304865041001209969) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G015082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082F02AtanP1_exact : (q11EdgeS000G015082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G015082F02AtanP1 := by
  have hBridge1 : q11EdgeS000G015082F02AtanP1 = N3.frac (9304865041001209969) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_53c0f80278e5f065
  have hBridge2 : q11EdgeS000G015082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G015082F02AtanDown = N3.frac (3050387687) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3050387687 : Int) * (3050387687 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (9304865041001209969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G015082F02AtanDown * q11EdgeS000G015082F02AtanDown) = N3.frac (9304865041001209969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082F02AtanDown ^ 2) = (q11EdgeS000G015082F02AtanDown * q11EdgeS000G015082F02AtanDown) := pow_two q11EdgeS000G015082F02AtanDown
  have hBridge10 : (q11EdgeS000G015082F02AtanDown ^ 2) = N3.frac (9304865041001209969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9304865041001209969 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (9304865041001209969 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082F02AtanP0 * (q11EdgeS000G015082F02AtanDown ^ 2)) = N3.frac (9304865041001209969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9304865041001209969 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (9304865041001209969 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082F02AtanP0 * (q11EdgeS000G015082F02AtanDown ^ 2)) = q11EdgeS000G015082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082F02AtanDown ^ 2) 0 q11EdgeS000G015082F02AtanP0 q11EdgeS000G015082F02AtanP1 q11EdgeS000G015082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_911ac5a0aac78204 : q11EdgeS000G015082F02AtanP2 = N3.frac (86580513431246448877497588922024980961) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G015082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082F02AtanP2_exact : (q11EdgeS000G015082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G015082F02AtanP2 := by
  have hBridge1 : q11EdgeS000G015082F02AtanP2 = N3.frac (86580513431246448877497588922024980961) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_911ac5a0aac78204
  have hBridge2 : q11EdgeS000G015082F02AtanP1 = N3.frac (9304865041001209969) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_53c0f80278e5f065
  have hBridge3 : q11EdgeS000G015082F02AtanDown = N3.frac (3050387687) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3050387687 : Int) * (3050387687 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (9304865041001209969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G015082F02AtanDown * q11EdgeS000G015082F02AtanDown) = N3.frac (9304865041001209969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082F02AtanDown ^ 2) = (q11EdgeS000G015082F02AtanDown * q11EdgeS000G015082F02AtanDown) := pow_two q11EdgeS000G015082F02AtanDown
  have hBridge10 : (q11EdgeS000G015082F02AtanDown ^ 2) = N3.frac (9304865041001209969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9304865041001209969 : Int) * (9304865041001209969 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (86580513431246448877497588922024980961 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082F02AtanP1 * (q11EdgeS000G015082F02AtanDown ^ 2)) = N3.frac (86580513431246448877497588922024980961) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (86580513431246448877497588922024980961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (86580513431246448877497588922024980961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082F02AtanP1 * (q11EdgeS000G015082F02AtanDown ^ 2)) = q11EdgeS000G015082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082F02AtanDown ^ 2) 1 q11EdgeS000G015082F02AtanP1 q11EdgeS000G015082F02AtanP2 q11EdgeS000G015082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e937f1b2e42ded99 : q11EdgeS000G015082F02AtanP3 = N3.frac (805619992658340798952876898556840977152869878045188400209) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G015082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082F02AtanP3_exact : (q11EdgeS000G015082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G015082F02AtanP3 := by
  have hBridge1 : q11EdgeS000G015082F02AtanP3 = N3.frac (805619992658340798952876898556840977152869878045188400209) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e937f1b2e42ded99
  have hBridge2 : q11EdgeS000G015082F02AtanP2 = N3.frac (86580513431246448877497588922024980961) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_911ac5a0aac78204
  have hBridge3 : q11EdgeS000G015082F02AtanDown = N3.frac (3050387687) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3050387687 : Int) * (3050387687 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (9304865041001209969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G015082F02AtanDown * q11EdgeS000G015082F02AtanDown) = N3.frac (9304865041001209969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082F02AtanDown ^ 2) = (q11EdgeS000G015082F02AtanDown * q11EdgeS000G015082F02AtanDown) := pow_two q11EdgeS000G015082F02AtanDown
  have hBridge10 : (q11EdgeS000G015082F02AtanDown ^ 2) = N3.frac (9304865041001209969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (86580513431246448877497588922024980961 : Int) * (9304865041001209969 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (805619992658340798952876898556840977152869878045188400209 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082F02AtanP2 * (q11EdgeS000G015082F02AtanDown ^ 2)) = N3.frac (805619992658340798952876898556840977152869878045188400209) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (805619992658340798952876898556840977152869878045188400209 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (805619992658340798952876898556840977152869878045188400209 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082F02AtanP2 * (q11EdgeS000G015082F02AtanDown ^ 2)) = q11EdgeS000G015082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082F02AtanDown ^ 2) 2 q11EdgeS000G015082F02AtanP2 q11EdgeS000G015082F02AtanP3 q11EdgeS000G015082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e83798a31a875f77 : q11EdgeS000G015082F02AtanP4 = N3.frac (7496185306018246732457530479716221173214088563364891644176909652132412483521) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G015082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082F02AtanP4_exact : (q11EdgeS000G015082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G015082F02AtanP4 := by
  have hBridge1 : q11EdgeS000G015082F02AtanP4 = N3.frac (7496185306018246732457530479716221173214088563364891644176909652132412483521) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e83798a31a875f77
  have hBridge2 : q11EdgeS000G015082F02AtanP3 = N3.frac (805619992658340798952876898556840977152869878045188400209) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e937f1b2e42ded99
  have hBridge3 : q11EdgeS000G015082F02AtanDown = N3.frac (3050387687) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3050387687 : Int) * (3050387687 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (9304865041001209969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G015082F02AtanDown * q11EdgeS000G015082F02AtanDown) = N3.frac (9304865041001209969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082F02AtanDown ^ 2) = (q11EdgeS000G015082F02AtanDown * q11EdgeS000G015082F02AtanDown) := pow_two q11EdgeS000G015082F02AtanDown
  have hBridge10 : (q11EdgeS000G015082F02AtanDown ^ 2) = N3.frac (9304865041001209969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (805619992658340798952876898556840977152869878045188400209 : Int) * (9304865041001209969 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (7496185306018246732457530479716221173214088563364891644176909652132412483521 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082F02AtanP3 * (q11EdgeS000G015082F02AtanDown ^ 2)) = N3.frac (7496185306018246732457530479716221173214088563364891644176909652132412483521) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7496185306018246732457530479716221173214088563364891644176909652132412483521 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (7496185306018246732457530479716221173214088563364891644176909652132412483521 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082F02AtanP3 * (q11EdgeS000G015082F02AtanDown ^ 2)) = q11EdgeS000G015082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082F02AtanDown ^ 2) 3 q11EdgeS000G015082F02AtanP3 q11EdgeS000G015082F02AtanP4 q11EdgeS000G015082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_02c8ac240b59890c : q11EdgeS000G015082F02AtanP5 = N3.frac (69750992594836141080795092969884050900960790038348626264179663896120169112101422492361273420849) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G015082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082F02AtanP5_exact : (q11EdgeS000G015082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G015082F02AtanP5 := by
  have hBridge1 : q11EdgeS000G015082F02AtanP5 = N3.frac (69750992594836141080795092969884050900960790038348626264179663896120169112101422492361273420849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_02c8ac240b59890c
  have hBridge2 : q11EdgeS000G015082F02AtanP4 = N3.frac (7496185306018246732457530479716221173214088563364891644176909652132412483521) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e83798a31a875f77
  have hBridge3 : q11EdgeS000G015082F02AtanDown = N3.frac (3050387687) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3050387687 : Int) * (3050387687 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (9304865041001209969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G015082F02AtanDown * q11EdgeS000G015082F02AtanDown) = N3.frac (9304865041001209969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082F02AtanDown ^ 2) = (q11EdgeS000G015082F02AtanDown * q11EdgeS000G015082F02AtanDown) := pow_two q11EdgeS000G015082F02AtanDown
  have hBridge10 : (q11EdgeS000G015082F02AtanDown ^ 2) = N3.frac (9304865041001209969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7496185306018246732457530479716221173214088563364891644176909652132412483521 : Int) * (9304865041001209969 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (69750992594836141080795092969884050900960790038348626264179663896120169112101422492361273420849 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082F02AtanP4 * (q11EdgeS000G015082F02AtanDown ^ 2)) = N3.frac (69750992594836141080795092969884050900960790038348626264179663896120169112101422492361273420849) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (69750992594836141080795092969884050900960790038348626264179663896120169112101422492361273420849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (69750992594836141080795092969884050900960790038348626264179663896120169112101422492361273420849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082F02AtanP4 * (q11EdgeS000G015082F02AtanDown ^ 2)) = q11EdgeS000G015082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082F02AtanDown ^ 2) 4 q11EdgeS000G015082F02AtanP4 q11EdgeS000G015082F02AtanP5 q11EdgeS000G015082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_16c92e00b34cacf1 : q11EdgeS000G015082F02AtanP6 = N3.frac (649023572570825082804793198350606359609660286174755766522101695779110660309945260820443902841972000517448751243681) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G015082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082F02AtanP6_exact : (q11EdgeS000G015082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G015082F02AtanP6 := by
  have hBridge1 : q11EdgeS000G015082F02AtanP6 = N3.frac (649023572570825082804793198350606359609660286174755766522101695779110660309945260820443902841972000517448751243681) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_16c92e00b34cacf1
  have hBridge2 : q11EdgeS000G015082F02AtanP5 = N3.frac (69750992594836141080795092969884050900960790038348626264179663896120169112101422492361273420849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_02c8ac240b59890c
  have hBridge3 : q11EdgeS000G015082F02AtanDown = N3.frac (3050387687) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3050387687 : Int) * (3050387687 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (9304865041001209969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G015082F02AtanDown * q11EdgeS000G015082F02AtanDown) = N3.frac (9304865041001209969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082F02AtanDown ^ 2) = (q11EdgeS000G015082F02AtanDown * q11EdgeS000G015082F02AtanDown) := pow_two q11EdgeS000G015082F02AtanDown
  have hBridge10 : (q11EdgeS000G015082F02AtanDown ^ 2) = N3.frac (9304865041001209969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (69750992594836141080795092969884050900960790038348626264179663896120169112101422492361273420849 : Int) * (9304865041001209969 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (649023572570825082804793198350606359609660286174755766522101695779110660309945260820443902841972000517448751243681 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082F02AtanP5 * (q11EdgeS000G015082F02AtanDown ^ 2)) = N3.frac (649023572570825082804793198350606359609660286174755766522101695779110660309945260820443902841972000517448751243681) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (649023572570825082804793198350606359609660286174755766522101695779110660309945260820443902841972000517448751243681 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (649023572570825082804793198350606359609660286174755766522101695779110660309945260820443902841972000517448751243681 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082F02AtanP5 * (q11EdgeS000G015082F02AtanDown ^ 2)) = q11EdgeS000G015082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082F02AtanDown ^ 2) 5 q11EdgeS000G015082F02AtanP5 q11EdgeS000G015082F02AtanP6 q11EdgeS000G015082F02AtanP5_exact hBridge19
def q11EdgeS000G015082F02AtanSeries : QI := ⟨((104721328817330407550553185622471507549915998295360041139917336200706093373040505405246385237733354460198910292789612170847393268708513984365566173894340353 : Rat) / (45045 * 2 ^ 507)), ((104721328834495832776259224462190367205487497802011133119468010925685188081689595010221817954853648642496436966621043562131316309170497528889692129314541823 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G015082F02AtanShifted : QI := ⟨((104721328817330407550553185622471507549915998295360041139917336200706093373040505405246385237733354460198910292789612170847393268708513984365566173894340353 : Rat) / (45045 * 2 ^ 507)), ((104721328834495832776259224462190367205487497802011133119468010925685188081689595010221817954853648642496436966621043562131316309170497528889692129314541823 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G015082F02AtanPositive : QI := ⟨((563465806648157887222082912811384575989993791657082650393998973221116347680563517004562259580631297326287267690861337991389504994950992290348112793031932576764310784476221 : Rat) / (859165191650390625 * 2 ^ 507)), ((563465806648485291727241794227641197434654126103771389835278838580269053844193144228483944889219542260180783153955600251005506220991614759670978248677116565130548376337347 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS000G015082F02AtanValue : QI := ⟨((1721008113411 : Rat) / 1099511627776), ((1721008113413 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_b1aa36008bcac2d3 : q11EdgeS000G015082F02AtanSeries.lo = N3.frac (104721328817330407550553185622471507549915998295360041139917336200706093373040505405246385237733354460198910292789612170847393268708513984365566173894340353) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G015082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6630360a279721d3 : q11EdgeS000G015082F02AtanSeries.hi = N3.frac (104721328834495832776259224462190367205487497802011133119468010925685188081689595010221817954853648642496436966621043562131316309170497528889692129314541823) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G015082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082F02AtanSeries_exact : atser q11EdgeS000G015082F02AtanRatio = q11EdgeS000G015082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G015082F02AtanRatio q11EdgeS000G015082F02AtanDown q11EdgeS000G015082F02AtanUp q11EdgeS000G015082F02AtanH0 q11EdgeS000G015082F02AtanP6 q11EdgeS000G015082F02AtanSeries
    q11EdgeS000G015082F02AtanDown_exact q11EdgeS000G015082F02AtanUp_exact q11EdgeS000G015082F02AtanH0_exact q11EdgeS000G015082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082F02AtanDown = N3.frac (3050387687) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G015082F02AtanUp = N3.frac (6100775375) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G015082F02AtanH0 = N3.frac (8737699225037897562687841983009283226657883789982905310018283366706300524085754638509155461354128037198102147460168425397) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_52c8c11ad29504c1
  have hBridge7 : q11EdgeS000G015082F02AtanP6 = N3.frac (649023572570825082804793198350606359609660286174755766522101695779110660309945260820443902841972000517448751243681) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_16c92e00b34cacf1
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (3050387687 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3050387687 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G015082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (3050387687 : Int) * (8737699225037897562687841983009283226657883789982905310018283366706300524085754638509155461354128037198102147460168425397 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (26653370128765044833590303809573180761292838874440748298166689326677804863992832881411463856083436511290568770380756087777186886739 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G015082F02AtanDown * q11EdgeS000G015082F02AtanH0) = N3.frac (26653370128765044833590303809573180761292838874440748298166689326677804863992832881411463856083436511290568770380756087777186886739) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (3050387687 : Int) * (649023572570825082804793198350606359609660286174755766522101695779110660309945260820443902841972000517448751243681 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1979773514342795768018496596830038348337201863200371320431265826166419030019896627250685599103375697177183299447250458955847 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G015082F02AtanDown * q11EdgeS000G015082F02AtanP6) = N3.frac (1979773514342795768018496596830038348337201863200371320431265826166419030019896627250685599103375697177183299447250458955847) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1979773514342795768018496596830038348337201863200371320431265826166419030019896627250685599103375697177183299447250458955847 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1979773514342795768018496596830038348337201863200371320431265826166419030019896627250685599103375697177183299447250458955847 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G015082F02AtanDown * q11EdgeS000G015082F02AtanP6) / (13 : Rat)) = N3.frac (1979773514342795768018496596830038348337201863200371320431265826166419030019896627250685599103375697177183299447250458955847) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((26653370128765044833590303809573180761292838874440748298166689326677804863992832881411463856083436511290568770380756087777186886739 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1979773514342795768018496596830038348337201863200371320431265826166419030019896627250685599103375697177183299447250458955847 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (104721328817330407550553185622471507549915998295360041139917336200706093373040505405246385237733354460198910292789612170847393268708513984365566173894340353 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G015082F02AtanDown * q11EdgeS000G015082F02AtanH0) - ((q11EdgeS000G015082F02AtanDown * q11EdgeS000G015082F02AtanP6) / (13 : Rat))) = N3.frac (104721328817330407550553185622471507549915998295360041139917336200706093373040505405246385237733354460198910292789612170847393268708513984365566173894340353) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((26653370128765044833590303809573180761292838874440748298166689326677804863992832881411463856083436511290568770380756087777186886739 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1979773514342795768018496596830038348337201863200371320431265826166419030019896627250685599103375697177183299447250458955847 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (104721328817330407550553185636191338004311572967728222555949501954682902285019078655835057413066638338236793919636863372633786850146394249535011854458360063 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G015082F02AtanDown * q11EdgeS000G015082F02AtanH0) + ((q11EdgeS000G015082F02AtanDown * q11EdgeS000G015082F02AtanP6) / (13 : Rat))) = N3.frac (104721328817330407550553185636191338004311572967728222555949501954682902285019078655835057413066638338236793919636863372633786850146394249535011854458360063) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((6100775375 : Int) * 549755813888 - (3050387687 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G015082F02AtanUp - q11EdgeS000G015082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((104721328817330407550553185636191338004311572967728222555949501954682902285019078655835057413066638338236793919636863372633786850146394249535011854458360063 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (104721328834495832776259224462190367205487497802011133119468010925685188081689595010221817954853648642496436966621043562131316309170497528889692129314541823 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G015082F02AtanDown * q11EdgeS000G015082F02AtanH0) + ((q11EdgeS000G015082F02AtanDown * q11EdgeS000G015082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G015082F02AtanUp - q11EdgeS000G015082F02AtanDown)) = N3.frac (104721328834495832776259224462190367205487497802011133119468010925685188081689595010221817954853648642496436966621043562131316309170497528889692129314541823) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G015082F02AtanSeries.lo = N3.frac (104721328817330407550553185622471507549915998295360041139917336200706093373040505405246385237733354460198910292789612170847393268708513984365566173894340353) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b1aa36008bcac2d3
  have hBridge52 : q11EdgeS000G015082F02AtanSeries.hi = N3.frac (104721328834495832776259224462190367205487497802011133119468010925685188081689595010221817954853648642496436966621043562131316309170497528889692129314541823) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6630360a279721d3
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (104721328817330407550553185622471507549915998295360041139917336200706093373040505405246385237733354460198910292789612170847393268708513984365566173894340353 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (104721328817330407550553185622471507549915998295360041139917336200706093373040505405246385237733354460198910292789612170847393268708513984365566173894340353 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G015082F02AtanDown * q11EdgeS000G015082F02AtanH0) - ((q11EdgeS000G015082F02AtanDown * q11EdgeS000G015082F02AtanP6) / (13 : Rat))) = q11EdgeS000G015082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (104721328834495832776259224462190367205487497802011133119468010925685188081689595010221817954853648642496436966621043562131316309170497528889692129314541823 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (104721328834495832776259224462190367205487497802011133119468010925685188081689595010221817954853648642496436966621043562131316309170497528889692129314541823 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G015082F02AtanDown * q11EdgeS000G015082F02AtanH0) + ((q11EdgeS000G015082F02AtanDown * q11EdgeS000G015082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G015082F02AtanUp - q11EdgeS000G015082F02AtanDown)) = q11EdgeS000G015082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a4955930eadf97b2 : q11EdgeS000G015082F02AtanShifted.lo = N3.frac (104721328817330407550553185622471507549915998295360041139917336200706093373040505405246385237733354460198910292789612170847393268708513984365566173894340353) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G015082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d0fa45dbc05123a4 : q11EdgeS000G015082F02AtanShifted.hi = N3.frac (104721328834495832776259224462190367205487497802011133119468010925685188081689595010221817954853648642496436966621043562131316309170497528889692129314541823) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G015082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082F02AtanShifted_exact : atanS q11EdgeS000G015082F02AtanReduced = q11EdgeS000G015082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G015082F02AtanReduced q11EdgeS000G015082F02AtanRatio q11EdgeS000G015082F02AtanIndex q11EdgeS000G015082F02AtanSeries q11EdgeS000G015082F02AtanShifted
    q11EdgeS000G015082F02AtanIndex_exact q11EdgeS000G015082F02AtanRatio_exact q11EdgeS000G015082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082F02AtanSeries.lo = N3.frac (104721328817330407550553185622471507549915998295360041139917336200706093373040505405246385237733354460198910292789612170847393268708513984365566173894340353) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b1aa36008bcac2d3
  have hBridge5 : q11EdgeS000G015082F02AtanSeries.hi = N3.frac (104721328834495832776259224462190367205487497802011133119468010925685188081689595010221817954853648642496436966621043562131316309170497528889692129314541823) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6630360a279721d3
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (104721328817330407550553185622471507549915998295360041139917336200706093373040505405246385237733354460198910292789612170847393268708513984365566173894340353 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (104721328817330407550553185622471507549915998295360041139917336200706093373040505405246385237733354460198910292789612170847393268708513984365566173894340353 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G015082F02AtanSeries.lo) = N3.frac (104721328817330407550553185622471507549915998295360041139917336200706093373040505405246385237733354460198910292789612170847393268708513984365566173894340353) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (104721328834495832776259224462190367205487497802011133119468010925685188081689595010221817954853648642496436966621043562131316309170497528889692129314541823 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (104721328834495832776259224462190367205487497802011133119468010925685188081689595010221817954853648642496436966621043562131316309170497528889692129314541823 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G015082F02AtanSeries.hi) = N3.frac (104721328834495832776259224462190367205487497802011133119468010925685188081689595010221817954853648642496436966621043562131316309170497528889692129314541823) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G015082F02AtanShifted.lo = N3.frac (104721328817330407550553185622471507549915998295360041139917336200706093373040505405246385237733354460198910292789612170847393268708513984365566173894340353) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a4955930eadf97b2
  have hBridge17 : q11EdgeS000G015082F02AtanShifted.hi = N3.frac (104721328834495832776259224462190367205487497802011133119468010925685188081689595010221817954853648642496436966621043562131316309170497528889692129314541823) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d0fa45dbc05123a4
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (104721328817330407550553185622471507549915998295360041139917336200706093373040505405246385237733354460198910292789612170847393268708513984365566173894340353 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (104721328817330407550553185622471507549915998295360041139917336200706093373040505405246385237733354460198910292789612170847393268708513984365566173894340353 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G015082F02AtanSeries.lo) = q11EdgeS000G015082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (104721328834495832776259224462190367205487497802011133119468010925685188081689595010221817954853648642496436966621043562131316309170497528889692129314541823 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (104721328834495832776259224462190367205487497802011133119468010925685188081689595010221817954853648642496436966621043562131316309170497528889692129314541823 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G015082F02AtanSeries.hi) = q11EdgeS000G015082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G015082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_bb30047b4e282cbd : q11EdgeS000G015082F02AtanPositive.lo = N3.frac (563465806648157887222082912811384575989993791657082650393998973221116347680563517004562259580631297326287267690861337991389504994950992290348112793031932576764310784476221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G015082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a47e7c752d14cf67 : q11EdgeS000G015082F02AtanPositive.hi = N3.frac (563465806648485291727241794227641197434654126103771389835278838580269053844193144228483944889219542260180783153955600251005506220991614759670978248677116565130548376337347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G015082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082F02AtanPositive_exact : atanP q11EdgeS000G015082F02AtanMagnitude = q11EdgeS000G015082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G015082F02AtanMagnitude q11EdgeS000G015082F02AtanReduced q11EdgeS000G015082F02AtanShifted q11EdgeS000G015082F02AtanPositive
    q11EdgeS000G015082F02AtanReduced_exact q11EdgeS000G015082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082F02AtanMagnitude = N3.frac (24533660676559794805829) (136128030950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (136128030950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136128030949999999999 rfl
  have hInt7 : (1 : Int) * 136128030950000000000 < (24533660676559794805829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24397532645609794805828 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G015082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G015082F02AtanShifted.lo = N3.frac (104721328817330407550553185622471507549915998295360041139917336200706093373040505405246385237733354460198910292789612170847393268708513984365566173894340353) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a4955930eadf97b2
  have hBridge24 : q11EdgeS000G015082F02AtanShifted.hi = N3.frac (104721328834495832776259224462190367205487497802011133119468010925685188081689595010221817954853648642496436966621043562131316309170497528889692129314541823) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d0fa45dbc05123a4
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (104721328834495832776259224462190367205487497802011133119468010925685188081689595010221817954853648642496436966621043562131316309170497528889692129314541823 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (563465806648157887222082912811384575989993791657082650393998973221116347680563517004562259580631297326287267690861337991389504994950992290348112793031932576764310784476221 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G015082F02AtanShifted.hi) = N3.frac (563465806648157887222082912811384575989993791657082650393998973221116347680563517004562259580631297326287267690861337991389504994950992290348112793031932576764310784476221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (104721328817330407550553185622471507549915998295360041139917336200706093373040505405246385237733354460198910292789612170847393268708513984365566173894340353 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (563465806648485291727241794227641197434654126103771389835278838580269053844193144228483944889219542260180783153955600251005506220991614759670978248677116565130548376337347 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G015082F02AtanShifted.lo) = N3.frac (563465806648485291727241794227641197434654126103771389835278838580269053844193144228483944889219542260180783153955600251005506220991614759670978248677116565130548376337347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G015082F02AtanPositive.lo = N3.frac (563465806648157887222082912811384575989993791657082650393998973221116347680563517004562259580631297326287267690861337991389504994950992290348112793031932576764310784476221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bb30047b4e282cbd
  have hBridge46 : q11EdgeS000G015082F02AtanPositive.hi = N3.frac (563465806648485291727241794227641197434654126103771389835278838580269053844193144228483944889219542260180783153955600251005506220991614759670978248677116565130548376337347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a47e7c752d14cf67
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (563465806648157887222082912811384575989993791657082650393998973221116347680563517004562259580631297326287267690861337991389504994950992290348112793031932576764310784476221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (563465806648157887222082912811384575989993791657082650393998973221116347680563517004562259580631297326287267690861337991389504994950992290348112793031932576764310784476221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G015082F02AtanShifted.hi) = q11EdgeS000G015082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (563465806648485291727241794227641197434654126103771389835278838580269053844193144228483944889219542260180783153955600251005506220991614759670978248677116565130548376337347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (563465806648485291727241794227641197434654126103771389835278838580269053844193144228483944889219542260180783153955600251005506220991614759670978248677116565130548376337347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G015082F02AtanShifted.lo) = q11EdgeS000G015082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G015082F02AtanValue_exact : atanI q11EdgeS000G015082F02AtanArgument = q11EdgeS000G015082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G015082F02AtanArgument q11EdgeS000G015082F02AtanMagnitude q11EdgeS000G015082F02AtanPositive q11EdgeS000G015082F02AtanValue
    q11EdgeS000G015082F02AtanMagnitude_exact q11EdgeS000G015082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082F02AtanArgument = N3.frac (24533660676559794805829) (136128030950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (136128030950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136128030949999999999 rfl
  have hInt7 : (0 : Int) * 136128030950000000000 ≤ (24533660676559794805829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24533660676559794805829 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G015082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G015082F02AtanPositive.lo = N3.frac (563465806648157887222082912811384575989993791657082650393998973221116347680563517004562259580631297326287267690861337991389504994950992290348112793031932576764310784476221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bb30047b4e282cbd
  have hBridge10 : q11EdgeS000G015082F02AtanPositive.hi = N3.frac (563465806648485291727241794227641197434654126103771389835278838580269053844193144228483944889219542260180783153955600251005506220991614759670978248677116565130548376337347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a47e7c752d14cf67
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1721008113411 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (563465806648157887222082912811384575989993791657082650393998973221116347680563517004562259580631297326287267690861337991389504994950992290348112793031932576764310784476221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 104888998279440265322018916832363782011834431964616222702531207115010557285288342319986824779867235989738319249296127448999090797849102249948680199302225742201263275114496 rfl
  have hInt13 : (563465806648157887222082912811384575989993791657082650393998973221116347680563517004562259580631297326287267690861337991389504994950992290348112793031932576764310784476221 : Int) * 1099511627776 < ((1721008113411 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 255096060149958442038196244040681149168826312576423458553022649515581109851060694117310297556119953362951355278355101551514071607203162227803232704172974257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS000G015082F02AtanPositive.lo) = N3.frac (1721008113411) 1099511627776 := root129_rdn_cert (1721008113411 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1721008113413 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (563465806648485291727241794227641197434654126103771389835278838580269053844193144228483944889219542260180783153955600251005506220991614759670978248677116565130548376337347 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 104889000258479053453477829116031881730473883714734071263084164612258527503155565873775762248124746914847395517878315188422459138261259405272942639400767210190240871350271 rfl
  have hInt17 : (563465806648485291727241794227641197434654126103771389835278838580269053844193144228483944889219542260180783153955600251005506220991614759670978248677116565130548376337347 : Int) * 1099511627776 ≤ (1721008113413 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 255096058170919653906737331757013049450186860826305609992469692018333139633193470563521360087862442437842279009772913812090703266791005072478970264074432789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS000G015082F02AtanPositive.hi) = N3.frac (1721008113413) 1099511627776 := root129_rup_cert (1721008113413 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G015082F02AtanValue.lo = N3.frac (1721008113411) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G015082F02AtanValue.hi = N3.frac (1721008113413) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1721008113411 : Int) * 1099511627776 = (1721008113411 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G015082F02AtanPositive.lo) = q11EdgeS000G015082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1721008113413 : Int) * 1099511627776 = (1721008113413 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G015082F02AtanPositive.hi) = q11EdgeS000G015082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G015082F02 : EV := ⟨⟨((3232055587725 : Rat) / 1099511627776), ((404006948479 : Rat) / 137438953472)⟩, ⟨((1748753699591 : Rat) / 1099511627776), ((3497507399225 : Rat) / 2199023255552)⟩, ⟨((1721008113411 : Rat) / 1099511627776), ((1721008113413 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G015082F02AtU_exact : edge q11EdgeS000G015082F02U q11EdgeS000G015082Y = q11EdgeS000G015082F02 := by
  refine q11Edge082_exact q11EdgeS000G015082F02U q11EdgeS000G015082Y q11EdgeS000G015082F02LogArgument q11EdgeS000G015082F02AtanArgument q11EdgeS000G015082F02LogValue q11EdgeS000G015082F02AtanValue q11EdgeS000G015082F02
    q11EdgeS000G015082F02LogArgument_exact q11EdgeS000G015082F02AtanArgument_exact q11EdgeS000G015082F02LogValue_exact q11EdgeS000G015082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082F02U = N3.frac (24533660676559794805829) (5000706731023829605000) := rfl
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
  have hInt18 : (0 : Int) * 5000706731023829605000 ≤ (24533660676559794805829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24533660676559794805829 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G015082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000141346204765921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000141346204765920 rfl
  have hInt22 : (0 : Int) * 1000141346204765921 ≤ (27225606190000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27225606190000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G015082F02LogValue.lo = N3.frac (1748753699591) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G015082F02LogValue.hi = N3.frac (3497507399225) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1748753699591 : Int) * (1099511627776 : Int) = (1748753699591 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082F02LogValue.lo) = N3.frac (1748753699591) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3497507399225 : Int) * (2199023255552 : Int) = (3497507399225 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082F02LogValue.hi) = N3.frac (3497507399225) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G015082F02AtanValue.lo = N3.frac (1721008113411) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G015082F02AtanValue.hi = N3.frac (1721008113413) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1748753699591 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (649242071815 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082F02LogValue.lo) - (1 : Rat)) = N3.frac (649242071815) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1099667039571682137607761821696000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (24533660676559794805829 : Int) * (649242071815 : Int) * (1099667039571682137607761821696000 : Int) = (3185656937371175157293539119721927 : Int) * 5000706731023829605000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G015082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082F02LogValue.lo) - (1 : Rat))) = N3.frac (3185656937371175157293539119721927) (1099667039571682137607761821696000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000141346204765921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (296246508505302300002091008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (27225606190000000 : Int) * (1721008113411 : Int) * (296246508505302300002091008 : Int) = (12622707205151601189140625 : Int) * 1000141346204765921 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G015082Y * q11EdgeS000G015082F02AtanValue.lo) = N3.frac (12622707205151601189140625) (296246508505302300002091008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1099667039571682137607761821696000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (296246508505302300002091008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1099667039571682137607761821696000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((3185656937371175157293539119721927 : Int) * 296246508505302300002091008 + (12622707205151601189140625 : Int) * 1099667039571682137607761821696000) * (1099667039571682137607761821696000 : Int) = (3232512426516697900907629119721927 : Int) * 1099667039571682137607761821696000 * 296246508505302300002091008 := rfl
  have hBridge57 : ((q11EdgeS000G015082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082F02AtanValue.lo)) = N3.frac (3232512426516697900907629119721927) (1099667039571682137607761821696000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3497507399225 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1298484143673 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082F02LogValue.hi) - (1 : Rat)) = N3.frac (1298484143673) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (10996670395716821376077618216960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (24533660676559794805829 : Int) * (1298484143673 : Int) * (10996670395716821376077618216960000 : Int) = (31856569374766698982027462373869917 : Int) * 5000706731023829605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G015082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082F02LogValue.hi) - (1 : Rat))) = N3.frac (31856569374766698982027462373869917) (10996670395716821376077618216960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000141346204765921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8591148746653766700060639232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (27225606190000000 : Int) * (1721008113413 : Int) * (8591148746653766700060639232 : Int) = (366058508949821834581796875 : Int) * 1000141346204765921 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G015082Y * q11EdgeS000G015082F02AtanValue.hi) = N3.frac (366058508949821834581796875) (8591148746653766700060639232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10996670395716821376077618216960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8591148746653766700060639232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10996670395716821376077618216960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((31856569374766698982027462373869917 : Int) * 8591148746653766700060639232 + (366058508949821834581796875 : Int) * 10996670395716821376077618216960000) * (10996670395716821376077618216960000 : Int) = (32325124266222470930292162373869917 : Int) * 10996670395716821376077618216960000 * 8591148746653766700060639232 := rfl
  have hBridge77 : ((q11EdgeS000G015082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082F02AtanValue.hi)) = N3.frac (32325124266222470930292162373869917) (10996670395716821376077618216960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1099667039571682137607761821696000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3232055587725 : Int) * 1099667039571682137607761821696000 ≤ (3232512426516697900907629119721927 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 858151138650681098872003967844352 rfl
  have hInt80 : (3232512426516697900907629119721927 : Int) * 1099511627776 < ((3232055587725 : Int)+1) * 1099667039571682137607761821696000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 241515900921001038735757853851647 rfl
  have hBridge81 : (rdn ((q11EdgeS000G015082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082F02AtanValue.lo))) = N3.frac (3232055587725) 1099511627776 := root129_rdn_cert (3232055587725 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10996670395716821376077618216960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3232055587832 : Int)-1) * 10996670395716821376077618216960000 < (32325124266222470930292162373869917 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3460089841003811649565835334254591 rfl
  have hInt84 : (32325124266222470930292162373869917 : Int) * 1099511627776 ≤ (3232055587832 : Int) * 10996670395716821376077618216960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7536580554713009726511782882705408 rfl
  have hBridge85 : (rup ((q11EdgeS000G015082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082F02AtanValue.hi))) = N3.frac (3232055587832) 1099511627776 := root129_rup_cert (3232055587832 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G015082F02.g.lo = N3.frac (3232055587725) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3232055587725 : Int) * 1099511627776 = (3232055587725 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G015082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082F02AtanValue.lo))) = q11EdgeS000G015082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G015082F02.g.hi = N3.frac (404006948479) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3232055587832 : Int) * 137438953472 = (404006948479 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G015082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082F02AtanValue.hi))) = q11EdgeS000G015082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G015082F02.l.lo = N3.frac (1748753699591) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1748753699591 : Int) * 1099511627776 = (1748753699591 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082F02LogValue.lo) = q11EdgeS000G015082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G015082F02.l.hi = N3.frac (3497507399225) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3497507399225 : Int) * 2199023255552 = (3497507399225 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082F02LogValue.hi) = q11EdgeS000G015082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G015082F02.a.lo = N3.frac (1721008113411) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1721008113411 : Int) * 1099511627776 = (1721008113411 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G015082F02AtanValue.lo = q11EdgeS000G015082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G015082F02.a.hi = N3.frac (1721008113413) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1721008113413 : Int) * 1099511627776 = (1721008113413 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G015082F02AtanValue.hi = q11EdgeS000G015082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G015082F02_exact : edge (q11EdgeS000G015082X + frequencyEdge 2) q11EdgeS000G015082Y = q11EdgeS000G015082F02 := by
  rw [q11EdgeS000G015082F02U_exact]
  exact q11EdgeS000G015082F02AtU_exact

end Li2Lean.P0.Q11Data
end
