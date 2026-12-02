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
def q11EdgeS000G015082F01U : Rat := ((19532953945535965200829 : Rat) / 5000706731023829605000)
def q11EdgeS000G015082F01LogArgument : Rat := ((381554820679239354351020824337309670302287241 : Rat) / 25007067809707036093241710360074456025000000)
def q11EdgeS000G015082F01AtanArgument : Rat := ((19532953945535965200829 : Rat) / 136128030950000000000)
theorem q11EdgeS000G015082F01U_exact : q11EdgeS000G015082X + frequencyEdge 1 = q11EdgeS000G015082F01U := by
  have hBridge1 : q11EdgeS000G015082X = N3.frac (12031893849000220793329) (5000706731023829605000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031893849000220793329 : Int) * 2 + (3 : Int) * 5000706731023829605000) * (5000706731023829605000 : Int) = (19532953945535965200829 : Int) * 5000706731023829605000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G015082X + frequencyEdge 1) = N3.frac (19532953945535965200829) (5000706731023829605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G015082F01U = N3.frac (19532953945535965200829) (5000706731023829605000) := rfl
  have hInt9 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19532953945535965200829 : Int) * 5000706731023829605000 = (19532953945535965200829 : Int) * 5000706731023829605000 := rfl
  have hBridge12 : (q11EdgeS000G015082X + frequencyEdge 1) = q11EdgeS000G015082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G015082F01LogArgument_exact : q11EdgeS000G015082F01U ^ 2 + q11EdgeS000G015082Y ^ 2 = q11EdgeS000G015082F01LogArgument := by
  have hBridge1 : q11EdgeS000G015082F01U = N3.frac (19532953945535965200829) (5000706731023829605000) := rfl
  have hInt2 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19532953945535965200829 : Int) * (19532953945535965200829 : Int) * (25007067809707036093241710360074456025000000 : Int) = (381536289838429030193118324337309670302287241 : Int) * 5000706731023829605000 * 5000706731023829605000 := rfl
  have hBridge6 : (q11EdgeS000G015082F01U * q11EdgeS000G015082F01U) = N3.frac (381536289838429030193118324337309670302287241) (25007067809707036093241710360074456025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082F01U ^ 2) = (q11EdgeS000G015082F01U * q11EdgeS000G015082F01U) := pow_two q11EdgeS000G015082F01U
  have hBridge8 : (q11EdgeS000G015082F01U ^ 2) = N3.frac (381536289838429030193118324337309670302287241) (25007067809707036093241710360074456025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((381536289838429030193118324337309670302287241 : Int) * 1000282712388281443729668414402978241 + (741233632412966316100000000000000 : Int) * 25007067809707036093241710360074456025000000) * (25007067809707036093241710360074456025000000 : Int) = (381554820679239354351020824337309670302287241 : Int) * 25007067809707036093241710360074456025000000 * 1000282712388281443729668414402978241 := rfl
  have hBridge21 : ((q11EdgeS000G015082F01U ^ 2) + (q11EdgeS000G015082Y ^ 2)) = N3.frac (381554820679239354351020824337309670302287241) (25007067809707036093241710360074456025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G015082F01LogArgument = N3.frac (381554820679239354351020824337309670302287241) (25007067809707036093241710360074456025000000) := rfl
  have hInt23 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (381554820679239354351020824337309670302287241 : Int) * 25007067809707036093241710360074456025000000 = (381554820679239354351020824337309670302287241 : Int) * 25007067809707036093241710360074456025000000 := rfl
  have hBridge26 : ((q11EdgeS000G015082F01U ^ 2) + (q11EdgeS000G015082Y ^ 2)) = q11EdgeS000G015082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G015082F01AtanArgument_exact : q11EdgeS000G015082F01U / q11EdgeS000G015082Y = q11EdgeS000G015082F01AtanArgument := by
  have hBridge1 : q11EdgeS000G015082F01U = N3.frac (19532953945535965200829) (5000706731023829605000) := rfl
  have hBridge2 : q11EdgeS000G015082Y = N3.frac (27225606190000000) (1000141346204765921) := rfl
  have hInt3 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000141346204765921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (136128030950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (27225606190000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19532953945535965200829 : Int) * 1000141346204765921 * (136128030950000000000 : Int) = (19532953945535965200829 : Int) * 5000706731023829605000 * (27225606190000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G015082F01U / q11EdgeS000G015082Y) = N3.frac (19532953945535965200829) (136128030950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G015082F01AtanArgument = N3.frac (19532953945535965200829) (136128030950000000000) := rfl
  have hInt10 : (136128030950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (136128030950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19532953945535965200829 : Int) * 136128030950000000000 = (19532953945535965200829 : Int) * 136128030950000000000 := rfl
  have hBridge13 : (q11EdgeS000G015082F01U / q11EdgeS000G015082Y) = q11EdgeS000G015082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G015082F01LogK : Int := 4
def q11EdgeS000G015082F01LogDown : Rat := ((1048513477177 : Rat) / 1099511627776)
def q11EdgeS000G015082F01LogUp : Rat := ((524256738589 : Rat) / 549755813888)
def q11EdgeS000G015082F01LogY : Rat := ((-50998150599 : Rat) / 2148025104953)
theorem q11EdgeS000G015082F01LogK_exact : logRed q11EdgeS000G015082F01LogArgument = q11EdgeS000G015082F01LogK := by
  have hBridge1 : q11EdgeS000G015082F01LogArgument = N3.frac (381554820679239354351020824337309670302287241) (25007067809707036093241710360074456025000000) := rfl
  have hInt2 : (25007067809707036093241710360074456025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2416152696552737482566627177785201254533639 : Int) * 381554820679239354351020824337309670302287241 + (36865366058990207934843766857957633856450339 : Int) * 25007067809707036093241710360074456025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G015082F01LogArgument.num = (381554820679239354351020824337309670302287241 : Int) ∧ q11EdgeS000G015082F01LogArgument.den = (25007067809707036093241710360074456025000000 : Nat) := N3.canonical hInt2 (-2416152696552737482566627177785201254533639) (36865366058990207934843766857957633856450339) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 381554820679239354351020824337309670302287241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (381554820679239354351020824337309670302287241 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 381554820679239354351020824337309670302287241 = 148 := N3.log2 hInt5 hInt6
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
  have hInt21 : (381554820679239354351020824337309670302287241 : Int) * 1 * (400113084955312577491867365761191296400000000 : Int) = (381554820679239354351020824337309670302287241 : Int) * 25007067809707036093241710360074456025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS000G015082F01LogArgument / pow2z (4 : Int)) = N3.frac (381554820679239354351020824337309670302287241) (400113084955312577491867365761191296400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (400113084955312577491867365761191296400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 400113084955312577491867365761191296399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (381554820679239354351020824337309670302287241 : Int) * 3 ≤ (4 : Int) * 400113084955312577491867365761191296400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 455787877783532246914406990032836174693138277 rfl
  have hBridge42 : (q11EdgeS000G015082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (400113084955312577491867365761191296400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 400113084955312577491867365761191296399999999 rfl
  have hInt45 : (2 : Int) * 400113084955312577491867365761191296400000000 ≤ (381554820679239354351020824337309670302287241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 344438292127092908069327741489546418106861723 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G015082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS000G015082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G015082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 381554820679239354351020824337309670302287241 : Int) - (Nat.log2 25007067809707036093241710360074456025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G015082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS000G015082F01LogDown_exact : rdn (q11EdgeS000G015082F01LogArgument / pow2z q11EdgeS000G015082F01LogK) = q11EdgeS000G015082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G015082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS000G015082F01LogK]
  have hBridge8 : pow2z q11EdgeS000G015082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082F01LogArgument = N3.frac (381554820679239354351020824337309670302287241) (25007067809707036093241710360074456025000000) := rfl
  have hInt10 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (400113084955312577491867365761191296400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (381554820679239354351020824337309670302287241 : Int) * 1 * (400113084955312577491867365761191296400000000 : Int) = (381554820679239354351020824337309670302287241 : Int) * 25007067809707036093241710360074456025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082F01LogArgument / pow2z q11EdgeS000G015082F01LogK) = N3.frac (381554820679239354351020824337309670302287241) (400113084955312577491867365761191296400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (400113084955312577491867365761191296400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1048513477177 : Int) * 400113084955312577491867365761191296400000000 ≤ (381554820679239354351020824337309670302287241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 299052187090057541230750492421288065026006016 rfl
  have hInt18 : (381554820679239354351020824337309670302287241 : Int) * 1099511627776 < ((1048513477177 : Int)+1) * 400113084955312577491867365761191296400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101060897865255036261116873339903231373993983 rfl
  have hBridge19 : (rdn (q11EdgeS000G015082F01LogArgument / pow2z q11EdgeS000G015082F01LogK)) = N3.frac (1048513477177) 1099511627776 := root129_rdn_cert (1048513477177 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G015082F01LogDown = N3.frac (1048513477177) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1048513477177 : Int) * 1099511627776 = (1048513477177 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G015082F01LogArgument / pow2z q11EdgeS000G015082F01LogK)) = q11EdgeS000G015082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G015082F01LogUp_exact : rup (q11EdgeS000G015082F01LogArgument / pow2z q11EdgeS000G015082F01LogK) = q11EdgeS000G015082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G015082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS000G015082F01LogK]
  have hBridge8 : pow2z q11EdgeS000G015082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082F01LogArgument = N3.frac (381554820679239354351020824337309670302287241) (25007067809707036093241710360074456025000000) := rfl
  have hInt10 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (400113084955312577491867365761191296400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (381554820679239354351020824337309670302287241 : Int) * 1 * (400113084955312577491867365761191296400000000 : Int) = (381554820679239354351020824337309670302287241 : Int) * 25007067809707036093241710360074456025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082F01LogArgument / pow2z q11EdgeS000G015082F01LogK) = N3.frac (381554820679239354351020824337309670302287241) (400113084955312577491867365761191296400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (400113084955312577491867365761191296400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1048513477178 : Int)-1) * 400113084955312577491867365761191296400000000 < (381554820679239354351020824337309670302287241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 299052187090057541230750492421288065026006015 rfl
  have hInt18 : (381554820679239354351020824337309670302287241 : Int) * 1099511627776 ≤ (1048513477178 : Int) * 400113084955312577491867365761191296400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 101060897865255036261116873339903231373993984 rfl
  have hBridge19 : (rup (q11EdgeS000G015082F01LogArgument / pow2z q11EdgeS000G015082F01LogK)) = N3.frac (1048513477178) 1099511627776 := root129_rup_cert (1048513477178 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G015082F01LogUp = N3.frac (524256738589) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1048513477178 : Int) * 549755813888 = (524256738589 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G015082F01LogArgument / pow2z q11EdgeS000G015082F01LogK)) = q11EdgeS000G015082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G015082F01LogY_exact : logCoordinate q11EdgeS000G015082F01LogDown = q11EdgeS000G015082F01LogY := by
  have hBridge1 : q11EdgeS000G015082F01LogDown = N3.frac (1048513477177) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1048513477177 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-50998150599 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G015082F01LogDown - (1 : Rat)) = N3.frac (-50998150599) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1048513477177 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2148025104953 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G015082F01LogDown + (1 : Rat)) = N3.frac (2148025104953) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2148025104953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2148025104953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-50998150599 : Int) * 1099511627776 * (2148025104953 : Int) = (-50998150599 : Int) * 1099511627776 * (2148025104953 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G015082F01LogDown - (1 : Rat)) / (q11EdgeS000G015082F01LogDown + (1 : Rat))) = N3.frac (-50998150599) (2148025104953) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G015082F01LogDown = ((q11EdgeS000G015082F01LogDown - (1 : Rat)) / (q11EdgeS000G015082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G015082F01LogDown = N3.frac (-50998150599) (2148025104953) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G015082F01LogY = N3.frac (-50998150599) (2148025104953) := rfl
  have hInt23 : (2148025104953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2148025104953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-50998150599 : Int) * 2148025104953 = (-50998150599 : Int) * 2148025104953 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G015082F01LogDown = q11EdgeS000G015082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G015082F01LogH0 : Rat := ((10457916101933259896492905503930732714226938876425205350021966506850735205616606490126492634040228509608621321121462913020284 : Rat) / 10455950844977887667783755859919652147732847114076389637405883184182860244334994076416845955537098627910840186619743527400245)
def q11EdgeS000G015082F01LogH1 : Rat := ((2266896764044510562088227748338575350290378471885464339236383572911405277024864570523669438250460517 : Rat) / 6798390109180004371662334101532937133020683226193533054438874450802856129896692497870342516966126415)
def q11EdgeS000G015082F01LogH2 : Rat := ((98267751061059486038765837808145323496566960156657583661011950525708788704 : Rat) / 491140922330427915621207852430442262350336271650021134379626510258749026645)
def q11EdgeS000G015082F01LogH3 : Rat := ((3042634734198136880089528950177732763621859306675 : Rat) / 21289105365859481275931097947568756233483449219681)
def q11EdgeS000G015082F01LogH4 : Rat := ((4616139788079316170271228 : Rat) / 41526106663575119986189881)
def q11EdgeS000G015082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G015082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G015082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G015082F01LogP1 : Rat := ((2600811364518284058801 : Rat) / 4614011851508346665132209)
def q11EdgeS000G015082F01LogP2 : Rat := ((6764219753807458636087988394735238425557601 : Rat) / 21289105365859481275931097947568756233483449219681)
def q11EdgeS000G015082F01LogP3 : Rat := ((17592459607801507957322811356306128106226440628356214337896496401 : Rat) / 98228184466085583124241570486088452470067254330004226875925302051749805329)
def q11EdgeS000G015082F01LogP4 : Rat := ((45754668877799036321565608940398796401043921805064246218868851275382007987347768875201 : Rat) / 453226007278666958110822273435529142201378881746235536962591630053523741993112833191356167797741761)
def q11EdgeS000G015082F01LogP5 : Rat := ((118999262797150776468458074428116633180202354392046759462727703469522385444750257982120261291914832714694001 : Rat) / 2091190168995577533556751171983930429546569422815277927481176636836572048866998815283369191107419725582168037323948705480049)
def q11EdgeS000G015082F01LogP6 : Rat := ((309494635052127587177423692296644672461194978681244667902842948909277915949944296831062813627426555354607398968013908071005952801 : Rat) / 9648776223503337054986362488577230540134268856412761627695911424092419656813830089573707601294827232500294630128140812943772433169111067589396798241)
theorem q11EdgeS000G015082F01LogH6_exact : hsum (q11EdgeS000G015082F01LogY ^ 2) 6 0 = q11EdgeS000G015082F01LogH6 := by
  have hBridge1 : q11EdgeS000G015082F01LogY = N3.frac (-50998150599) (2148025104953) := rfl
  have hInt2 : (2148025104953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2148025104953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4614011851508346665132209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50998150599 : Int) * (-50998150599 : Int) * (4614011851508346665132209 : Int) = (2600811364518284058801 : Int) * 2148025104953 * 2148025104953 := rfl
  have hBridge6 : (q11EdgeS000G015082F01LogY * q11EdgeS000G015082F01LogY) = N3.frac (2600811364518284058801) (4614011851508346665132209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082F01LogY ^ 2) = (q11EdgeS000G015082F01LogY * q11EdgeS000G015082F01LogY) := pow_two q11EdgeS000G015082F01LogY
  have hBridge8 : (q11EdgeS000G015082F01LogY ^ 2) = N3.frac (2600811364518284058801) (4614011851508346665132209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G015082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G015082F01LogH5_exact : hsum (q11EdgeS000G015082F01LogY ^ 2) 5 1 = q11EdgeS000G015082F01LogH5 := by
  have hBridge1 : q11EdgeS000G015082F01LogY = N3.frac (-50998150599) (2148025104953) := rfl
  have hInt2 : (2148025104953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2148025104953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4614011851508346665132209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50998150599 : Int) * (-50998150599 : Int) * (4614011851508346665132209 : Int) = (2600811364518284058801 : Int) * 2148025104953 * 2148025104953 := rfl
  have hBridge6 : (q11EdgeS000G015082F01LogY * q11EdgeS000G015082F01LogY) = N3.frac (2600811364518284058801) (4614011851508346665132209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082F01LogY ^ 2) = (q11EdgeS000G015082F01LogY * q11EdgeS000G015082F01LogY) := pow_two q11EdgeS000G015082F01LogY
  have hBridge8 : (q11EdgeS000G015082F01LogY ^ 2) = N3.frac (2600811364518284058801) (4614011851508346665132209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4614011851508346665132209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2600811364518284058801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4614011851508346665132209 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G015082F01LogY ^ 2) * q11EdgeS000G015082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G015082F01LogY ^ 2) * q11EdgeS000G015082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G015082F01LogY ^ 2) * q11EdgeS000G015082F01LogH6)) = q11EdgeS000G015082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082F01LogY ^ 2) 5 0 q11EdgeS000G015082F01LogH6 q11EdgeS000G015082F01LogH5 q11EdgeS000G015082F01LogH6_exact hBridge32
theorem q11EdgeS000G015082F01LogH4_exact : hsum (q11EdgeS000G015082F01LogY ^ 2) 4 2 = q11EdgeS000G015082F01LogH4 := by
  have hBridge1 : q11EdgeS000G015082F01LogY = N3.frac (-50998150599) (2148025104953) := rfl
  have hInt2 : (2148025104953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2148025104953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4614011851508346665132209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50998150599 : Int) * (-50998150599 : Int) * (4614011851508346665132209 : Int) = (2600811364518284058801 : Int) * 2148025104953 * 2148025104953 := rfl
  have hBridge6 : (q11EdgeS000G015082F01LogY * q11EdgeS000G015082F01LogY) = N3.frac (2600811364518284058801) (4614011851508346665132209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082F01LogY ^ 2) = (q11EdgeS000G015082F01LogY * q11EdgeS000G015082F01LogY) := pow_two q11EdgeS000G015082F01LogY
  have hBridge8 : (q11EdgeS000G015082F01LogY ^ 2) = N3.frac (2600811364518284058801) (4614011851508346665132209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082F01LogH4 = N3.frac (4616139788079316170271228) (41526106663575119986189881) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4614011851508346665132209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4614011851508346665132209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2600811364518284058801 : Int) * (1 : Int) * (4614011851508346665132209 : Int) = (236437396774389459891 : Int) * 4614011851508346665132209 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G015082F01LogY ^ 2) * q11EdgeS000G015082F01LogH5) = N3.frac (236437396774389459891) (4614011851508346665132209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4614011851508346665132209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (41526106663575119986189881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4614011851508346665132209 + (236437396774389459891 : Int) * 9) * (41526106663575119986189881 : Int) = (4616139788079316170271228 : Int) * 9 * 4614011851508346665132209 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G015082F01LogY ^ 2) * q11EdgeS000G015082F01LogH5)) = N3.frac (4616139788079316170271228) (41526106663575119986189881) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (41526106663575119986189881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (41526106663575119986189881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4616139788079316170271228 : Int) * 41526106663575119986189881 = (4616139788079316170271228 : Int) * 41526106663575119986189881 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G015082F01LogY ^ 2) * q11EdgeS000G015082F01LogH5)) = q11EdgeS000G015082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082F01LogY ^ 2) 4 1 q11EdgeS000G015082F01LogH5 q11EdgeS000G015082F01LogH4 q11EdgeS000G015082F01LogH5_exact hBridge32
theorem q11EdgeS000G015082F01LogH3_exact : hsum (q11EdgeS000G015082F01LogY ^ 2) 3 3 = q11EdgeS000G015082F01LogH3 := by
  have hBridge1 : q11EdgeS000G015082F01LogY = N3.frac (-50998150599) (2148025104953) := rfl
  have hInt2 : (2148025104953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2148025104953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4614011851508346665132209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50998150599 : Int) * (-50998150599 : Int) * (4614011851508346665132209 : Int) = (2600811364518284058801 : Int) * 2148025104953 * 2148025104953 := rfl
  have hBridge6 : (q11EdgeS000G015082F01LogY * q11EdgeS000G015082F01LogY) = N3.frac (2600811364518284058801) (4614011851508346665132209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082F01LogY ^ 2) = (q11EdgeS000G015082F01LogY * q11EdgeS000G015082F01LogY) := pow_two q11EdgeS000G015082F01LogY
  have hBridge8 : (q11EdgeS000G015082F01LogY ^ 2) = N3.frac (2600811364518284058801) (4614011851508346665132209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082F01LogH3 = N3.frac (3042634734198136880089528950177732763621859306675) (21289105365859481275931097947568756233483449219681) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082F01LogH4 = N3.frac (4616139788079316170271228) (41526106663575119986189881) := rfl
  have hInt19 : (4614011851508346665132209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (41526106663575119986189881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21289105365859481275931097947568756233483449219681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2600811364518284058801 : Int) * (4616139788079316170271228 : Int) * (21289105365859481275931097947568756233483449219681 : Int) = (1333967646782412099372100525053301695652275292 : Int) * 4614011851508346665132209 * 41526106663575119986189881 := rfl
  have hBridge23 : ((q11EdgeS000G015082F01LogY ^ 2) * q11EdgeS000G015082F01LogH4) = N3.frac (1333967646782412099372100525053301695652275292) (21289105365859481275931097947568756233483449219681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21289105365859481275931097947568756233483449219681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21289105365859481275931097947568756233483449219681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 21289105365859481275931097947568756233483449219681 + (1333967646782412099372100525053301695652275292 : Int) * 7) * (21289105365859481275931097947568756233483449219681 : Int) = (3042634734198136880089528950177732763621859306675 : Int) * 7 * 21289105365859481275931097947568756233483449219681 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G015082F01LogY ^ 2) * q11EdgeS000G015082F01LogH4)) = N3.frac (3042634734198136880089528950177732763621859306675) (21289105365859481275931097947568756233483449219681) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21289105365859481275931097947568756233483449219681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21289105365859481275931097947568756233483449219681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3042634734198136880089528950177732763621859306675 : Int) * 21289105365859481275931097947568756233483449219681 = (3042634734198136880089528950177732763621859306675 : Int) * 21289105365859481275931097947568756233483449219681 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G015082F01LogY ^ 2) * q11EdgeS000G015082F01LogH4)) = q11EdgeS000G015082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082F01LogY ^ 2) 3 2 q11EdgeS000G015082F01LogH4 q11EdgeS000G015082F01LogH3 q11EdgeS000G015082F01LogH4_exact hBridge32
theorem q11EdgeS000G015082F01LogH2_exact : hsum (q11EdgeS000G015082F01LogY ^ 2) 2 4 = q11EdgeS000G015082F01LogH2 := by
  have hBridge1 : q11EdgeS000G015082F01LogY = N3.frac (-50998150599) (2148025104953) := rfl
  have hInt2 : (2148025104953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2148025104953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4614011851508346665132209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50998150599 : Int) * (-50998150599 : Int) * (4614011851508346665132209 : Int) = (2600811364518284058801 : Int) * 2148025104953 * 2148025104953 := rfl
  have hBridge6 : (q11EdgeS000G015082F01LogY * q11EdgeS000G015082F01LogY) = N3.frac (2600811364518284058801) (4614011851508346665132209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082F01LogY ^ 2) = (q11EdgeS000G015082F01LogY * q11EdgeS000G015082F01LogY) := pow_two q11EdgeS000G015082F01LogY
  have hBridge8 : (q11EdgeS000G015082F01LogY ^ 2) = N3.frac (2600811364518284058801) (4614011851508346665132209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082F01LogH2 = N3.frac (98267751061059486038765837808145323496566960156657583661011950525708788704) (491140922330427915621207852430442262350336271650021134379626510258749026645) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082F01LogH3 = N3.frac (3042634734198136880089528950177732763621859306675) (21289105365859481275931097947568756233483449219681) := rfl
  have hInt19 : (4614011851508346665132209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21289105365859481275931097947568756233483449219681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (98228184466085583124241570486088452470067254330004226875925302051749805329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2600811364518284058801 : Int) * (3042634734198136880089528950177732763621859306675 : Int) * (98228184466085583124241570486088452470067254330004226875925302051749805329 : Int) = (7913318994780582904853464411374205299941165330671357017329694791796675 : Int) * 4614011851508346665132209 * 21289105365859481275931097947568756233483449219681 := rfl
  have hBridge23 : ((q11EdgeS000G015082F01LogY ^ 2) * q11EdgeS000G015082F01LogH3) = N3.frac (7913318994780582904853464411374205299941165330671357017329694791796675) (98228184466085583124241570486088452470067254330004226875925302051749805329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (98228184466085583124241570486088452470067254330004226875925302051749805329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (491140922330427915621207852430442262350336271650021134379626510258749026645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 98228184466085583124241570486088452470067254330004226875925302051749805329 + (7913318994780582904853464411374205299941165330671357017329694791796675 : Int) * 5) * (491140922330427915621207852430442262350336271650021134379626510258749026645 : Int) = (98267751061059486038765837808145323496566960156657583661011950525708788704 : Int) * 5 * 98228184466085583124241570486088452470067254330004226875925302051749805329 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G015082F01LogY ^ 2) * q11EdgeS000G015082F01LogH3)) = N3.frac (98267751061059486038765837808145323496566960156657583661011950525708788704) (491140922330427915621207852430442262350336271650021134379626510258749026645) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (491140922330427915621207852430442262350336271650021134379626510258749026645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (491140922330427915621207852430442262350336271650021134379626510258749026645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (98267751061059486038765837808145323496566960156657583661011950525708788704 : Int) * 491140922330427915621207852430442262350336271650021134379626510258749026645 = (98267751061059486038765837808145323496566960156657583661011950525708788704 : Int) * 491140922330427915621207852430442262350336271650021134379626510258749026645 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G015082F01LogY ^ 2) * q11EdgeS000G015082F01LogH3)) = q11EdgeS000G015082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082F01LogY ^ 2) 2 3 q11EdgeS000G015082F01LogH3 q11EdgeS000G015082F01LogH2 q11EdgeS000G015082F01LogH3_exact hBridge32
theorem q11EdgeS000G015082F01LogH1_exact : hsum (q11EdgeS000G015082F01LogY ^ 2) 1 5 = q11EdgeS000G015082F01LogH1 := by
  have hBridge1 : q11EdgeS000G015082F01LogY = N3.frac (-50998150599) (2148025104953) := rfl
  have hInt2 : (2148025104953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2148025104953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4614011851508346665132209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50998150599 : Int) * (-50998150599 : Int) * (4614011851508346665132209 : Int) = (2600811364518284058801 : Int) * 2148025104953 * 2148025104953 := rfl
  have hBridge6 : (q11EdgeS000G015082F01LogY * q11EdgeS000G015082F01LogY) = N3.frac (2600811364518284058801) (4614011851508346665132209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082F01LogY ^ 2) = (q11EdgeS000G015082F01LogY * q11EdgeS000G015082F01LogY) := pow_two q11EdgeS000G015082F01LogY
  have hBridge8 : (q11EdgeS000G015082F01LogY ^ 2) = N3.frac (2600811364518284058801) (4614011851508346665132209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082F01LogH1 = N3.frac (2266896764044510562088227748338575350290378471885464339236383572911405277024864570523669438250460517) (6798390109180004371662334101532937133020683226193533054438874450802856129896692497870342516966126415) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082F01LogH2 = N3.frac (98267751061059486038765837808145323496566960156657583661011950525708788704) (491140922330427915621207852430442262350336271650021134379626510258749026645) := rfl
  have hInt19 : (4614011851508346665132209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (491140922330427915621207852430442262350336271650021134379626510258749026645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2266130036393334790554111367177645711006894408731177684812958150267618709965564165956780838988708805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2600811364518284058801 : Int) * (98267751061059486038765837808145323496566960156657583661011950525708788704 : Int) * (2266130036393334790554111367177645711006894408731177684812958150267618709965564165956780838988708805 : Int) = (255575883725257178038793720309879761161354384762218141141807547928855686433468188962866420583904 : Int) * 4614011851508346665132209 * 491140922330427915621207852430442262350336271650021134379626510258749026645 := rfl
  have hBridge23 : ((q11EdgeS000G015082F01LogY ^ 2) * q11EdgeS000G015082F01LogH2) = N3.frac (255575883725257178038793720309879761161354384762218141141807547928855686433468188962866420583904) (2266130036393334790554111367177645711006894408731177684812958150267618709965564165956780838988708805) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2266130036393334790554111367177645711006894408731177684812958150267618709965564165956780838988708805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6798390109180004371662334101532937133020683226193533054438874450802856129896692497870342516966126415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2266130036393334790554111367177645711006894408731177684812958150267618709965564165956780838988708805 + (255575883725257178038793720309879761161354384762218141141807547928855686433468188962866420583904 : Int) * 3) * (6798390109180004371662334101532937133020683226193533054438874450802856129896692497870342516966126415 : Int) = (2266896764044510562088227748338575350290378471885464339236383572911405277024864570523669438250460517 : Int) * 3 * 2266130036393334790554111367177645711006894408731177684812958150267618709965564165956780838988708805 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G015082F01LogY ^ 2) * q11EdgeS000G015082F01LogH2)) = N3.frac (2266896764044510562088227748338575350290378471885464339236383572911405277024864570523669438250460517) (6798390109180004371662334101532937133020683226193533054438874450802856129896692497870342516966126415) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6798390109180004371662334101532937133020683226193533054438874450802856129896692497870342516966126415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6798390109180004371662334101532937133020683226193533054438874450802856129896692497870342516966126415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2266896764044510562088227748338575350290378471885464339236383572911405277024864570523669438250460517 : Int) * 6798390109180004371662334101532937133020683226193533054438874450802856129896692497870342516966126415 = (2266896764044510562088227748338575350290378471885464339236383572911405277024864570523669438250460517 : Int) * 6798390109180004371662334101532937133020683226193533054438874450802856129896692497870342516966126415 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G015082F01LogY ^ 2) * q11EdgeS000G015082F01LogH2)) = q11EdgeS000G015082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082F01LogY ^ 2) 1 4 q11EdgeS000G015082F01LogH2 q11EdgeS000G015082F01LogH1 q11EdgeS000G015082F01LogH2_exact hBridge32
theorem q11EdgeS000G015082F01LogH0_exact : hsum (q11EdgeS000G015082F01LogY ^ 2) 0 6 = q11EdgeS000G015082F01LogH0 := by
  have hBridge1 : q11EdgeS000G015082F01LogY = N3.frac (-50998150599) (2148025104953) := rfl
  have hInt2 : (2148025104953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2148025104953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4614011851508346665132209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50998150599 : Int) * (-50998150599 : Int) * (4614011851508346665132209 : Int) = (2600811364518284058801 : Int) * 2148025104953 * 2148025104953 := rfl
  have hBridge6 : (q11EdgeS000G015082F01LogY * q11EdgeS000G015082F01LogY) = N3.frac (2600811364518284058801) (4614011851508346665132209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082F01LogY ^ 2) = (q11EdgeS000G015082F01LogY * q11EdgeS000G015082F01LogY) := pow_two q11EdgeS000G015082F01LogY
  have hBridge8 : (q11EdgeS000G015082F01LogY ^ 2) = N3.frac (2600811364518284058801) (4614011851508346665132209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082F01LogH0 = N3.frac (10457916101933259896492905503930732714226938876425205350021966506850735205616606490126492634040228509608621321121462913020284) (10455950844977887667783755859919652147732847114076389637405883184182860244334994076416845955537098627910840186619743527400245) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082F01LogH1 = N3.frac (2266896764044510562088227748338575350290378471885464339236383572911405277024864570523669438250460517) (6798390109180004371662334101532937133020683226193533054438874450802856129896692497870342516966126415) := rfl
  have hInt19 : (4614011851508346665132209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6798390109180004371662334101532937133020683226193533054438874450802856129896692497870342516966126415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10455950844977887667783755859919652147732847114076389637405883184182860244334994076416845955537098627910840186619743527400245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2600811364518284058801 : Int) * (2266896764044510562088227748338575350290378471885464339236383572911405277024864570523669438250460517 : Int) * (10455950844977887667783755859919652147732847114076389637405883184182860244334994076416845955537098627910840186619743527400245 : Int) = (1965256955372228709149644011080566494091762348815712616083322667874961281612413709646678503129881697781134501719385620039 : Int) * 4614011851508346665132209 * 6798390109180004371662334101532937133020683226193533054438874450802856129896692497870342516966126415 := rfl
  have hBridge23 : ((q11EdgeS000G015082F01LogY ^ 2) * q11EdgeS000G015082F01LogH1) = N3.frac (1965256955372228709149644011080566494091762348815712616083322667874961281612413709646678503129881697781134501719385620039) (10455950844977887667783755859919652147732847114076389637405883184182860244334994076416845955537098627910840186619743527400245) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10455950844977887667783755859919652147732847114076389637405883184182860244334994076416845955537098627910840186619743527400245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10455950844977887667783755859919652147732847114076389637405883184182860244334994076416845955537098627910840186619743527400245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10455950844977887667783755859919652147732847114076389637405883184182860244334994076416845955537098627910840186619743527400245 + (1965256955372228709149644011080566494091762348815712616083322667874961281612413709646678503129881697781134501719385620039 : Int) * 1) * (10455950844977887667783755859919652147732847114076389637405883184182860244334994076416845955537098627910840186619743527400245 : Int) = (10457916101933259896492905503930732714226938876425205350021966506850735205616606490126492634040228509608621321121462913020284 : Int) * 1 * 10455950844977887667783755859919652147732847114076389637405883184182860244334994076416845955537098627910840186619743527400245 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G015082F01LogY ^ 2) * q11EdgeS000G015082F01LogH1)) = N3.frac (10457916101933259896492905503930732714226938876425205350021966506850735205616606490126492634040228509608621321121462913020284) (10455950844977887667783755859919652147732847114076389637405883184182860244334994076416845955537098627910840186619743527400245) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10455950844977887667783755859919652147732847114076389637405883184182860244334994076416845955537098627910840186619743527400245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10455950844977887667783755859919652147732847114076389637405883184182860244334994076416845955537098627910840186619743527400245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10457916101933259896492905503930732714226938876425205350021966506850735205616606490126492634040228509608621321121462913020284 : Int) * 10455950844977887667783755859919652147732847114076389637405883184182860244334994076416845955537098627910840186619743527400245 = (10457916101933259896492905503930732714226938876425205350021966506850735205616606490126492634040228509608621321121462913020284 : Int) * 10455950844977887667783755859919652147732847114076389637405883184182860244334994076416845955537098627910840186619743527400245 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G015082F01LogY ^ 2) * q11EdgeS000G015082F01LogH1)) = q11EdgeS000G015082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082F01LogY ^ 2) 0 5 q11EdgeS000G015082F01LogH1 q11EdgeS000G015082F01LogH0 q11EdgeS000G015082F01LogH1_exact hBridge32
theorem q11EdgeS000G015082F01LogP0_exact : (q11EdgeS000G015082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G015082F01LogP0 := by
  have hBridge1 : q11EdgeS000G015082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G015082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G015082F01LogP1_exact : (q11EdgeS000G015082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G015082F01LogP1 := by
  have hBridge1 : q11EdgeS000G015082F01LogP1 = N3.frac (2600811364518284058801) (4614011851508346665132209) := rfl
  have hBridge2 : q11EdgeS000G015082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G015082F01LogY = N3.frac (-50998150599) (2148025104953) := rfl
  have hInt4 : (2148025104953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2148025104953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4614011851508346665132209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50998150599 : Int) * (-50998150599 : Int) * (4614011851508346665132209 : Int) = (2600811364518284058801 : Int) * 2148025104953 * 2148025104953 := rfl
  have hBridge8 : (q11EdgeS000G015082F01LogY * q11EdgeS000G015082F01LogY) = N3.frac (2600811364518284058801) (4614011851508346665132209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082F01LogY ^ 2) = (q11EdgeS000G015082F01LogY * q11EdgeS000G015082F01LogY) := pow_two q11EdgeS000G015082F01LogY
  have hBridge10 : (q11EdgeS000G015082F01LogY ^ 2) = N3.frac (2600811364518284058801) (4614011851508346665132209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4614011851508346665132209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4614011851508346665132209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2600811364518284058801 : Int) * (4614011851508346665132209 : Int) = (2600811364518284058801 : Int) * 1 * 4614011851508346665132209 := rfl
  have hBridge15 : (q11EdgeS000G015082F01LogP0 * (q11EdgeS000G015082F01LogY ^ 2)) = N3.frac (2600811364518284058801) (4614011851508346665132209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4614011851508346665132209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4614011851508346665132209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2600811364518284058801 : Int) * 4614011851508346665132209 = (2600811364518284058801 : Int) * 4614011851508346665132209 := rfl
  have hBridge19 : (q11EdgeS000G015082F01LogP0 * (q11EdgeS000G015082F01LogY ^ 2)) = q11EdgeS000G015082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082F01LogY ^ 2) 0 q11EdgeS000G015082F01LogP0 q11EdgeS000G015082F01LogP1 q11EdgeS000G015082F01LogP0_exact hBridge19
theorem q11EdgeS000G015082F01LogP2_exact : (q11EdgeS000G015082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G015082F01LogP2 := by
  have hBridge1 : q11EdgeS000G015082F01LogP2 = N3.frac (6764219753807458636087988394735238425557601) (21289105365859481275931097947568756233483449219681) := rfl
  have hBridge2 : q11EdgeS000G015082F01LogP1 = N3.frac (2600811364518284058801) (4614011851508346665132209) := rfl
  have hBridge3 : q11EdgeS000G015082F01LogY = N3.frac (-50998150599) (2148025104953) := rfl
  have hInt4 : (2148025104953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2148025104953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4614011851508346665132209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50998150599 : Int) * (-50998150599 : Int) * (4614011851508346665132209 : Int) = (2600811364518284058801 : Int) * 2148025104953 * 2148025104953 := rfl
  have hBridge8 : (q11EdgeS000G015082F01LogY * q11EdgeS000G015082F01LogY) = N3.frac (2600811364518284058801) (4614011851508346665132209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082F01LogY ^ 2) = (q11EdgeS000G015082F01LogY * q11EdgeS000G015082F01LogY) := pow_two q11EdgeS000G015082F01LogY
  have hBridge10 : (q11EdgeS000G015082F01LogY ^ 2) = N3.frac (2600811364518284058801) (4614011851508346665132209) := hBridge9.trans hBridge8
  have hInt11 : (4614011851508346665132209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4614011851508346665132209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21289105365859481275931097947568756233483449219681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2600811364518284058801 : Int) * (2600811364518284058801 : Int) * (21289105365859481275931097947568756233483449219681 : Int) = (6764219753807458636087988394735238425557601 : Int) * 4614011851508346665132209 * 4614011851508346665132209 := rfl
  have hBridge15 : (q11EdgeS000G015082F01LogP1 * (q11EdgeS000G015082F01LogY ^ 2)) = N3.frac (6764219753807458636087988394735238425557601) (21289105365859481275931097947568756233483449219681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21289105365859481275931097947568756233483449219681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21289105365859481275931097947568756233483449219681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6764219753807458636087988394735238425557601 : Int) * 21289105365859481275931097947568756233483449219681 = (6764219753807458636087988394735238425557601 : Int) * 21289105365859481275931097947568756233483449219681 := rfl
  have hBridge19 : (q11EdgeS000G015082F01LogP1 * (q11EdgeS000G015082F01LogY ^ 2)) = q11EdgeS000G015082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082F01LogY ^ 2) 1 q11EdgeS000G015082F01LogP1 q11EdgeS000G015082F01LogP2 q11EdgeS000G015082F01LogP1_exact hBridge19
theorem q11EdgeS000G015082F01LogP3_exact : (q11EdgeS000G015082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G015082F01LogP3 := by
  have hBridge1 : q11EdgeS000G015082F01LogP3 = N3.frac (17592459607801507957322811356306128106226440628356214337896496401) (98228184466085583124241570486088452470067254330004226875925302051749805329) := rfl
  have hBridge2 : q11EdgeS000G015082F01LogP2 = N3.frac (6764219753807458636087988394735238425557601) (21289105365859481275931097947568756233483449219681) := rfl
  have hBridge3 : q11EdgeS000G015082F01LogY = N3.frac (-50998150599) (2148025104953) := rfl
  have hInt4 : (2148025104953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2148025104953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4614011851508346665132209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50998150599 : Int) * (-50998150599 : Int) * (4614011851508346665132209 : Int) = (2600811364518284058801 : Int) * 2148025104953 * 2148025104953 := rfl
  have hBridge8 : (q11EdgeS000G015082F01LogY * q11EdgeS000G015082F01LogY) = N3.frac (2600811364518284058801) (4614011851508346665132209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082F01LogY ^ 2) = (q11EdgeS000G015082F01LogY * q11EdgeS000G015082F01LogY) := pow_two q11EdgeS000G015082F01LogY
  have hBridge10 : (q11EdgeS000G015082F01LogY ^ 2) = N3.frac (2600811364518284058801) (4614011851508346665132209) := hBridge9.trans hBridge8
  have hInt11 : (21289105365859481275931097947568756233483449219681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4614011851508346665132209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (98228184466085583124241570486088452470067254330004226875925302051749805329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6764219753807458636087988394735238425557601 : Int) * (2600811364518284058801 : Int) * (98228184466085583124241570486088452470067254330004226875925302051749805329 : Int) = (17592459607801507957322811356306128106226440628356214337896496401 : Int) * 21289105365859481275931097947568756233483449219681 * 4614011851508346665132209 := rfl
  have hBridge15 : (q11EdgeS000G015082F01LogP2 * (q11EdgeS000G015082F01LogY ^ 2)) = N3.frac (17592459607801507957322811356306128106226440628356214337896496401) (98228184466085583124241570486088452470067254330004226875925302051749805329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (98228184466085583124241570486088452470067254330004226875925302051749805329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (98228184466085583124241570486088452470067254330004226875925302051749805329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17592459607801507957322811356306128106226440628356214337896496401 : Int) * 98228184466085583124241570486088452470067254330004226875925302051749805329 = (17592459607801507957322811356306128106226440628356214337896496401 : Int) * 98228184466085583124241570486088452470067254330004226875925302051749805329 := rfl
  have hBridge19 : (q11EdgeS000G015082F01LogP2 * (q11EdgeS000G015082F01LogY ^ 2)) = q11EdgeS000G015082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082F01LogY ^ 2) 2 q11EdgeS000G015082F01LogP2 q11EdgeS000G015082F01LogP3 q11EdgeS000G015082F01LogP2_exact hBridge19
theorem q11EdgeS000G015082F01LogP4_exact : (q11EdgeS000G015082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G015082F01LogP4 := by
  have hBridge1 : q11EdgeS000G015082F01LogP4 = N3.frac (45754668877799036321565608940398796401043921805064246218868851275382007987347768875201) (453226007278666958110822273435529142201378881746235536962591630053523741993112833191356167797741761) := rfl
  have hBridge2 : q11EdgeS000G015082F01LogP3 = N3.frac (17592459607801507957322811356306128106226440628356214337896496401) (98228184466085583124241570486088452470067254330004226875925302051749805329) := rfl
  have hBridge3 : q11EdgeS000G015082F01LogY = N3.frac (-50998150599) (2148025104953) := rfl
  have hInt4 : (2148025104953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2148025104953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4614011851508346665132209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50998150599 : Int) * (-50998150599 : Int) * (4614011851508346665132209 : Int) = (2600811364518284058801 : Int) * 2148025104953 * 2148025104953 := rfl
  have hBridge8 : (q11EdgeS000G015082F01LogY * q11EdgeS000G015082F01LogY) = N3.frac (2600811364518284058801) (4614011851508346665132209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082F01LogY ^ 2) = (q11EdgeS000G015082F01LogY * q11EdgeS000G015082F01LogY) := pow_two q11EdgeS000G015082F01LogY
  have hBridge10 : (q11EdgeS000G015082F01LogY ^ 2) = N3.frac (2600811364518284058801) (4614011851508346665132209) := hBridge9.trans hBridge8
  have hInt11 : (98228184466085583124241570486088452470067254330004226875925302051749805329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4614011851508346665132209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (453226007278666958110822273435529142201378881746235536962591630053523741993112833191356167797741761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17592459607801507957322811356306128106226440628356214337896496401 : Int) * (2600811364518284058801 : Int) * (453226007278666958110822273435529142201378881746235536962591630053523741993112833191356167797741761 : Int) = (45754668877799036321565608940398796401043921805064246218868851275382007987347768875201 : Int) * 98228184466085583124241570486088452470067254330004226875925302051749805329 * 4614011851508346665132209 := rfl
  have hBridge15 : (q11EdgeS000G015082F01LogP3 * (q11EdgeS000G015082F01LogY ^ 2)) = N3.frac (45754668877799036321565608940398796401043921805064246218868851275382007987347768875201) (453226007278666958110822273435529142201378881746235536962591630053523741993112833191356167797741761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (453226007278666958110822273435529142201378881746235536962591630053523741993112833191356167797741761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (453226007278666958110822273435529142201378881746235536962591630053523741993112833191356167797741761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (45754668877799036321565608940398796401043921805064246218868851275382007987347768875201 : Int) * 453226007278666958110822273435529142201378881746235536962591630053523741993112833191356167797741761 = (45754668877799036321565608940398796401043921805064246218868851275382007987347768875201 : Int) * 453226007278666958110822273435529142201378881746235536962591630053523741993112833191356167797741761 := rfl
  have hBridge19 : (q11EdgeS000G015082F01LogP3 * (q11EdgeS000G015082F01LogY ^ 2)) = q11EdgeS000G015082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082F01LogY ^ 2) 3 q11EdgeS000G015082F01LogP3 q11EdgeS000G015082F01LogP4 q11EdgeS000G015082F01LogP3_exact hBridge19
theorem q11EdgeS000G015082F01LogP5_exact : (q11EdgeS000G015082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G015082F01LogP5 := by
  have hBridge1 : q11EdgeS000G015082F01LogP5 = N3.frac (118999262797150776468458074428116633180202354392046759462727703469522385444750257982120261291914832714694001) (2091190168995577533556751171983930429546569422815277927481176636836572048866998815283369191107419725582168037323948705480049) := rfl
  have hBridge2 : q11EdgeS000G015082F01LogP4 = N3.frac (45754668877799036321565608940398796401043921805064246218868851275382007987347768875201) (453226007278666958110822273435529142201378881746235536962591630053523741993112833191356167797741761) := rfl
  have hBridge3 : q11EdgeS000G015082F01LogY = N3.frac (-50998150599) (2148025104953) := rfl
  have hInt4 : (2148025104953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2148025104953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4614011851508346665132209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50998150599 : Int) * (-50998150599 : Int) * (4614011851508346665132209 : Int) = (2600811364518284058801 : Int) * 2148025104953 * 2148025104953 := rfl
  have hBridge8 : (q11EdgeS000G015082F01LogY * q11EdgeS000G015082F01LogY) = N3.frac (2600811364518284058801) (4614011851508346665132209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082F01LogY ^ 2) = (q11EdgeS000G015082F01LogY * q11EdgeS000G015082F01LogY) := pow_two q11EdgeS000G015082F01LogY
  have hBridge10 : (q11EdgeS000G015082F01LogY ^ 2) = N3.frac (2600811364518284058801) (4614011851508346665132209) := hBridge9.trans hBridge8
  have hInt11 : (453226007278666958110822273435529142201378881746235536962591630053523741993112833191356167797741761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4614011851508346665132209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2091190168995577533556751171983930429546569422815277927481176636836572048866998815283369191107419725582168037323948705480049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (45754668877799036321565608940398796401043921805064246218868851275382007987347768875201 : Int) * (2600811364518284058801 : Int) * (2091190168995577533556751171983930429546569422815277927481176636836572048866998815283369191107419725582168037323948705480049 : Int) = (118999262797150776468458074428116633180202354392046759462727703469522385444750257982120261291914832714694001 : Int) * 453226007278666958110822273435529142201378881746235536962591630053523741993112833191356167797741761 * 4614011851508346665132209 := rfl
  have hBridge15 : (q11EdgeS000G015082F01LogP4 * (q11EdgeS000G015082F01LogY ^ 2)) = N3.frac (118999262797150776468458074428116633180202354392046759462727703469522385444750257982120261291914832714694001) (2091190168995577533556751171983930429546569422815277927481176636836572048866998815283369191107419725582168037323948705480049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2091190168995577533556751171983930429546569422815277927481176636836572048866998815283369191107419725582168037323948705480049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2091190168995577533556751171983930429546569422815277927481176636836572048866998815283369191107419725582168037323948705480049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (118999262797150776468458074428116633180202354392046759462727703469522385444750257982120261291914832714694001 : Int) * 2091190168995577533556751171983930429546569422815277927481176636836572048866998815283369191107419725582168037323948705480049 = (118999262797150776468458074428116633180202354392046759462727703469522385444750257982120261291914832714694001 : Int) * 2091190168995577533556751171983930429546569422815277927481176636836572048866998815283369191107419725582168037323948705480049 := rfl
  have hBridge19 : (q11EdgeS000G015082F01LogP4 * (q11EdgeS000G015082F01LogY ^ 2)) = q11EdgeS000G015082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082F01LogY ^ 2) 4 q11EdgeS000G015082F01LogP4 q11EdgeS000G015082F01LogP5 q11EdgeS000G015082F01LogP4_exact hBridge19
theorem q11EdgeS000G015082F01LogP6_exact : (q11EdgeS000G015082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G015082F01LogP6 := by
  have hBridge1 : q11EdgeS000G015082F01LogP6 = N3.frac (309494635052127587177423692296644672461194978681244667902842948909277915949944296831062813627426555354607398968013908071005952801) (9648776223503337054986362488577230540134268856412761627695911424092419656813830089573707601294827232500294630128140812943772433169111067589396798241) := rfl
  have hBridge2 : q11EdgeS000G015082F01LogP5 = N3.frac (118999262797150776468458074428116633180202354392046759462727703469522385444750257982120261291914832714694001) (2091190168995577533556751171983930429546569422815277927481176636836572048866998815283369191107419725582168037323948705480049) := rfl
  have hBridge3 : q11EdgeS000G015082F01LogY = N3.frac (-50998150599) (2148025104953) := rfl
  have hInt4 : (2148025104953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2148025104953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4614011851508346665132209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50998150599 : Int) * (-50998150599 : Int) * (4614011851508346665132209 : Int) = (2600811364518284058801 : Int) * 2148025104953 * 2148025104953 := rfl
  have hBridge8 : (q11EdgeS000G015082F01LogY * q11EdgeS000G015082F01LogY) = N3.frac (2600811364518284058801) (4614011851508346665132209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082F01LogY ^ 2) = (q11EdgeS000G015082F01LogY * q11EdgeS000G015082F01LogY) := pow_two q11EdgeS000G015082F01LogY
  have hBridge10 : (q11EdgeS000G015082F01LogY ^ 2) = N3.frac (2600811364518284058801) (4614011851508346665132209) := hBridge9.trans hBridge8
  have hInt11 : (2091190168995577533556751171983930429546569422815277927481176636836572048866998815283369191107419725582168037323948705480049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4614011851508346665132209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9648776223503337054986362488577230540134268856412761627695911424092419656813830089573707601294827232500294630128140812943772433169111067589396798241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (118999262797150776468458074428116633180202354392046759462727703469522385444750257982120261291914832714694001 : Int) * (2600811364518284058801 : Int) * (9648776223503337054986362488577230540134268856412761627695911424092419656813830089573707601294827232500294630128140812943772433169111067589396798241 : Int) = (309494635052127587177423692296644672461194978681244667902842948909277915949944296831062813627426555354607398968013908071005952801 : Int) * 2091190168995577533556751171983930429546569422815277927481176636836572048866998815283369191107419725582168037323948705480049 * 4614011851508346665132209 := rfl
  have hBridge15 : (q11EdgeS000G015082F01LogP5 * (q11EdgeS000G015082F01LogY ^ 2)) = N3.frac (309494635052127587177423692296644672461194978681244667902842948909277915949944296831062813627426555354607398968013908071005952801) (9648776223503337054986362488577230540134268856412761627695911424092419656813830089573707601294827232500294630128140812943772433169111067589396798241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9648776223503337054986362488577230540134268856412761627695911424092419656813830089573707601294827232500294630128140812943772433169111067589396798241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9648776223503337054986362488577230540134268856412761627695911424092419656813830089573707601294827232500294630128140812943772433169111067589396798241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (309494635052127587177423692296644672461194978681244667902842948909277915949944296831062813627426555354607398968013908071005952801 : Int) * 9648776223503337054986362488577230540134268856412761627695911424092419656813830089573707601294827232500294630128140812943772433169111067589396798241 = (309494635052127587177423692296644672461194978681244667902842948909277915949944296831062813627426555354607398968013908071005952801 : Int) * 9648776223503337054986362488577230540134268856412761627695911424092419656813830089573707601294827232500294630128140812943772433169111067589396798241 := rfl
  have hBridge19 : (q11EdgeS000G015082F01LogP5 * (q11EdgeS000G015082F01LogY ^ 2)) = q11EdgeS000G015082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082F01LogY ^ 2) 5 q11EdgeS000G015082F01LogP5 q11EdgeS000G015082F01LogP6 q11EdgeS000G015082F01LogP5_exact hBridge19
def q11EdgeS000G015082F01LogPositive : QI := ⟨((749068695921 : Rat) / 274877906944), ((1498137391843 : Rat) / 549755813888)⟩
theorem q11EdgeS000G015082F01LogPositive_exact : logPos q11EdgeS000G015082F01LogArgument q11EdgeS000G015082F01LogK = q11EdgeS000G015082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G015082F01LogArgument q11EdgeS000G015082F01LogK q11EdgeS000G015082F01LogDown q11EdgeS000G015082F01LogUp q11EdgeS000G015082F01LogY q11EdgeS000G015082F01LogH0 q11EdgeS000G015082F01LogP6 q11EdgeS000G015082F01LogPositive
    q11EdgeS000G015082F01LogDown_exact q11EdgeS000G015082F01LogUp_exact q11EdgeS000G015082F01LogY_exact q11EdgeS000G015082F01LogH0_exact q11EdgeS000G015082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082F01LogDown = N3.frac (1048513477177) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G015082F01LogUp = N3.frac (524256738589) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G015082F01LogY = N3.frac (-50998150599) (2148025104953) := rfl
  have hBridge7 : q11EdgeS000G015082F01LogH0 = N3.frac (10457916101933259896492905503930732714226938876425205350021966506850735205616606490126492634040228509608621321121462913020284) (10455950844977887667783755859919652147732847114076389637405883184182860244334994076416845955537098627910840186619743527400245) := rfl
  have hBridge8 : q11EdgeS000G015082F01LogP6 = N3.frac (309494635052127587177423692296644672461194978681244667902842948909277915949944296831062813627426555354607398968013908071005952801) (9648776223503337054986362488577230540134268856412761627695911424092419656813830089573707601294827232500294630128140812943772433169111067589396798241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1048513477177 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1048513477176 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G015082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2148025104953 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2148025104952 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-50998150599 : Int) * 1 < (0 : Int) * 2148025104953 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50998150598 rfl
  have hBridge16 : q11EdgeS000G015082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G015082F01LogY) = N3.frac (50998150599) (2148025104953) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-50998150599) (2148025104953))
  have hInt18 : (2148025104953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10455950844977887667783755859919652147732847114076389637405883184182860244334994076416845955537098627910840186619743527400245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22459644911167036190555446577912439570781100783219440014548093841364046205881406874685928835819809851703294786990284696745853697362913485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-50998150599 : Int) * (10457916101933259896492905503930732714226938876425205350021966506850735205616606490126492634040228509608621321121462913020284 : Int) * (22459644911167036190555446577912439570781100783219440014548093841364046205881406874685928835819809851703294786990284696745853697362913485 : Int) = (-533334380318099423248352346824535493424561458682700473199920755874507759229906928438791677910447767357393788683314705209401681373750116 : Int) * 2148025104953 * 10455950844977887667783755859919652147732847114076389637405883184182860244334994076416845955537098627910840186619743527400245 := rfl
  have hBridge22 : (q11EdgeS000G015082F01LogY * q11EdgeS000G015082F01LogH0) = N3.frac (-533334380318099423248352346824535493424561458682700473199920755874507759229906928438791677910447767357393788683314705209401681373750116) (22459644911167036190555446577912439570781100783219440014548093841364046205881406874685928835819809851703294786990284696745853697362913485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (22459644911167036190555446577912439570781100783219440014548093841364046205881406874685928835819809851703294786990284696745853697362913485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22459644911167036190555446577912439570781100783219440014548093841364046205881406874685928835819809851703294786990284696745853697362913485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-533334380318099423248352346824535493424561458682700473199920755874507759229906928438791677910447767357393788683314705209401681373750116 : Int) * (22459644911167036190555446577912439570781100783219440014548093841364046205881406874685928835819809851703294786990284696745853697362913485 : Int) = (-1066668760636198846496704693649070986849122917365400946399841511749015518459813856877583355820895534714787577366629410418803362747500232 : Int) * 1 * 22459644911167036190555446577912439570781100783219440014548093841364046205881406874685928835819809851703294786990284696745853697362913485 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G015082F01LogY * q11EdgeS000G015082F01LogH0)) = N3.frac (-1066668760636198846496704693649070986849122917365400946399841511749015518459813856877583355820895534714787577366629410418803362747500232) (22459644911167036190555446577912439570781100783219440014548093841364046205881406874685928835819809851703294786990284696745853697362913485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2148025104953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9648776223503337054986362488577230540134268856412761627695911424092419656813830089573707601294827232500294630128140812943772433169111067589396798241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20725813560158766562882815216509807894617989739007941582420081248305111426099247619738472661300655144787447905484421985562309521645827979356427934251586190787673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50998150599 : Int) * (309494635052127587177423692296644672461194978681244667902842948909277915949944296831062813627426555354607398968013908071005952801 : Int) * (20725813560158766562882815216509807894617989739007941582420081248305111426099247619738472661300655144787447905484421985562309521645827979356427934251586190787673 : Int) = (15783654007970946906236754792574921188567049506288709990474926208720617945960123395451699830600168946786077981090450467731703166370883877799 : Int) * 2148025104953 * 9648776223503337054986362488577230540134268856412761627695911424092419656813830089573707601294827232500294630128140812943772433169111067589396798241 := rfl
  have hBridge32 : ((-q11EdgeS000G015082F01LogY) * q11EdgeS000G015082F01LogP6) = N3.frac (15783654007970946906236754792574921188567049506288709990474926208720617945960123395451699830600168946786077981090450467731703166370883877799) (20725813560158766562882815216509807894617989739007941582420081248305111426099247619738472661300655144787447905484421985562309521645827979356427934251586190787673) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2148025104953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2148025104953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4614011851508346665132209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-50998150599 : Int) * (-50998150599 : Int) * (4614011851508346665132209 : Int) = (2600811364518284058801 : Int) * 2148025104953 * 2148025104953 := rfl
  have hBridge37 : (q11EdgeS000G015082F01LogY * q11EdgeS000G015082F01LogY) = N3.frac (2600811364518284058801) (4614011851508346665132209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G015082F01LogY ^ 2) = (q11EdgeS000G015082F01LogY * q11EdgeS000G015082F01LogY) := pow_two q11EdgeS000G015082F01LogY
  have hBridge39 : (q11EdgeS000G015082F01LogY ^ 2) = N3.frac (2600811364518284058801) (4614011851508346665132209) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4614011851508346665132209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4614011851508346665132209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4614011851508346665132209 - (2600811364518284058801 : Int) * 1) * (4614011851508346665132209 : Int) = (4611411040143828381073408 : Int) * 1 * 4614011851508346665132209 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G015082F01LogY ^ 2)) = N3.frac (4611411040143828381073408) (4614011851508346665132209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (20725813560158766562882815216509807894617989739007941582420081248305111426099247619738472661300655144787447905484421985562309521645827979356427934251586190787673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4614011851508346665132209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (20714130900213164868052738266202118230948452068141589884153004724467162553859808132553311219764701588927891821555928561297853957725914611213433168841326907621376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4611411040143828381073408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (15783654007970946906236754792574921188567049506288709990474926208720617945960123395451699830600168946786077981090450467731703166370883877799 : Int) * 4614011851508346665132209 * (20714130900213164868052738266202118230948452068141589884153004724467162553859808132553311219764701588927891821555928561297853957725914611213433168841326907621376 : Int) = (15783654007970946906236754792574921188567049506288709990474926208720617945960123395451699830600168946786077981090450467731703166370883877799 : Int) * 20725813560158766562882815216509807894617989739007941582420081248305111426099247619738472661300655144787447905484421985562309521645827979356427934251586190787673 * (4611411040143828381073408 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G015082F01LogY) * q11EdgeS000G015082F01LogP6) / ((1 : Rat) - (q11EdgeS000G015082F01LogY ^ 2))) = N3.frac (15783654007970946906236754792574921188567049506288709990474926208720617945960123395451699830600168946786077981090450467731703166370883877799) (20714130900213164868052738266202118230948452068141589884153004724467162553859808132553311219764701588927891821555928561297853957725914611213433168841326907621376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (20714130900213164868052738266202118230948452068141589884153004724467162553859808132553311219764701588927891821555928561297853957725914611213433168841326907621376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (10357065450106582434026369133101059115474226034070794942076502362233581276929904066276655609882350794463945910777964280648926978862957305606716584420663453810688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (15783654007970946906236754792574921188567049506288709990474926208720617945960123395451699830600168946786077981090450467731703166370883877799 : Int) * (10357065450106582434026369133101059115474226034070794942076502362233581276929904066276655609882350794463945910777964280648926978862957305606716584420663453810688 : Int) = (15783654007970946906236754792574921188567049506288709990474926208720617945960123395451699830600168946786077981090450467731703166370883877799 : Int) * 1 * 20714130900213164868052738266202118230948452068141589884153004724467162553859808132553311219764701588927891821555928561297853957725914611213433168841326907621376 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G015082F01LogY) * q11EdgeS000G015082F01LogP6) / ((1 : Rat) - (q11EdgeS000G015082F01LogY ^ 2)))) = N3.frac (15783654007970946906236754792574921188567049506288709990474926208720617945960123395451699830600168946786077981090450467731703166370883877799) (10357065450106582434026369133101059115474226034070794942076502362233581276929904066276655609882350794463945910777964280648926978862957305606716584420663453810688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS000G015082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS000G015082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G015082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G015082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((524256738589 : Int) * 1099511627776 - (1048513477177 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G015082F01LogUp - q11EdgeS000G015082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1048513477177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1048513477177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1048513477177 : Int) = (1 : Int) * 1099511627776 * (1048513477177 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G015082F01LogUp - q11EdgeS000G015082F01LogDown) / q11EdgeS000G015082F01LogDown) = N3.frac (1) (1048513477177) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (22459644911167036190555446577912439570781100783219440014548093841364046205881406874685928835819809851703294786990284696745853697362913485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (10357065450106582434026369133101059115474226034070794942076502362233581276929904066276655609882350794463945910777964280648926978862957305606716584420663453810688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (51785327250532912170131845665505295577371130170353974710382511811167906384649520331383278049411753972319729553889821403244634894314786528033582922103317269053440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1066668760636198846496704693649070986849122917365400946399841511749015518459813856877583355820895534714787577366629410418803362747500232 : Int) * 10357065450106582434026369133101059115474226034070794942076502362233581276929904066276655609882350794463945910777964280648926978862957305606716584420663453810688 - (15783654007970946906236754792574921188567049506288709990474926208720617945960123395451699830600168946786077981090450467731703166370883877799 : Int) * 22459644911167036190555446577912439570781100783219440014548093841364046205881406874685928835819809851703294786990284696745853697362913485) * (51785327250532912170131845665505295577371130170353974710382511811167906384649520331383278049411753972319729553889821403244634894314786528033582922103317269053440 : Int) = (-2459424049487151012755944459229661973204192371862769746808815357623551653413215812047948183393746855145463826770794086842859654190351179153015249540980863904323 : Int) * 22459644911167036190555446577912439570781100783219440014548093841364046205881406874685928835819809851703294786990284696745853697362913485 * 10357065450106582434026369133101059115474226034070794942076502362233581276929904066276655609882350794463945910777964280648926978862957305606716584420663453810688 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G015082F01LogY * q11EdgeS000G015082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G015082F01LogY) * q11EdgeS000G015082F01LogP6) / ((1 : Rat) - (q11EdgeS000G015082F01LogY ^ 2))))) = N3.frac (-2459424049487151012755944459229661973204192371862769746808815357623551653413215812047948183393746855145463826770794086842859654190351179153015249540980863904323) (51785327250532912170131845665505295577371130170353974710382511811167906384649520331383278049411753972319729553889821403244634894314786528033582922103317269053440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G015082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (51785327250532912170131845665505295577371130170353974710382511811167906384649520331383278049411753972319729553889821403244634894314786528033582922103317269053440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (4938633656552592484486755911398438985573876397166631194151164227597036970581962617052390866223502537948582606686575069736922730857351925662382404527980544000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-2459424049487151012755944459229661973204192371862769746808815357623551653413215812047948183393746855145463826770794086842859654190351179153015249540980863904323 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 51785327250532912170131845665505295577371130170353974710382511811167906384649520331383278049411753972319729553889821403244634894314786528033582922103317269053440) * (4938633656552592484486755911398438985573876397166631194151164227597036970581962617052390866223502537948582606686575069736922730857351925662382404527980544000000000000000000000 : Int) = (13458251024516756021608671691772218581419706578731996109875713818909747101669531543629327054715829167930016111303687680419365705544658940529824589540442104949143009934024009517 : Int) * 51785327250532912170131845665505295577371130170353974710382511811167906384649520331383278049411753972319729553889821403244634894314786528033582922103317269053440 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G015082F01LogY * q11EdgeS000G015082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G015082F01LogY) * q11EdgeS000G015082F01LogP6) / ((1 : Rat) - (q11EdgeS000G015082F01LogY ^ 2))))) + ((q11EdgeS000G015082F01LogK : Rat) * L2.lo)) = N3.frac (13458251024516756021608671691772218581419706578731996109875713818909747101669531543629327054715829167930016111303687680419365705544658940529824589540442104949143009934024009517) (4938633656552592484486755911398438985573876397166631194151164227597036970581962617052390866223502537948582606686575069736922730857351925662382404527980544000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (22459644911167036190555446577912439570781100783219440014548093841364046205881406874685928835819809851703294786990284696745853697362913485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (10357065450106582434026369133101059115474226034070794942076502362233581276929904066276655609882350794463945910777964280648926978862957305606716584420663453810688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (51785327250532912170131845665505295577371130170353974710382511811167906384649520331383278049411753972319729553889821403244634894314786528033582922103317269053440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1066668760636198846496704693649070986849122917365400946399841511749015518459813856877583355820895534714787577366629410418803362747500232 : Int) * 10357065450106582434026369133101059115474226034070794942076502362233581276929904066276655609882350794463945910777964280648926978862957305606716584420663453810688 + (15783654007970946906236754792574921188567049506288709990474926208720617945960123395451699830600168946786077981090450467731703166370883877799 : Int) * 22459644911167036190555446577912439570781100783219440014548093841364046205881406874685928835819809851703294786990284696745853697362913485) * (51785327250532912170131845665505295577371130170353974710382511811167906384649520331383278049411753972319729553889821403244634894314786528033582922103317269053440 : Int) = (-2459424049487151012598107919149952504141824823937020534923144862560664553508466549960742003934145621190946828464792397374998874379446674475698217877272025126333 : Int) * 22459644911167036190555446577912439570781100783219440014548093841364046205881406874685928835819809851703294786990284696745853697362913485 * 10357065450106582434026369133101059115474226034070794942076502362233581276929904066276655609882350794463945910777964280648926978862957305606716584420663453810688 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G015082F01LogY * q11EdgeS000G015082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G015082F01LogY) * q11EdgeS000G015082F01LogP6) / ((1 : Rat) - (q11EdgeS000G015082F01LogY ^ 2))))) = N3.frac (-2459424049487151012598107919149952504141824823937020534923144862560664553508466549960742003934145621190946828464792397374998874379446674475698217877272025126333) (51785327250532912170131845665505295577371130170353974710382511811167906384649520331383278049411753972319729553889821403244634894314786528033582922103317269053440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (51785327250532912170131845665505295577371130170353974710382511811167906384649520331383278049411753972319729553889821403244634894314786528033582922103317269053440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1048513477177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (51785327250532912170131845665505295577371130170353974710382511811167906384649520331383278049411753972319729553889821403244634894314786528033582922103317269053440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2459424049487151012598107919149952504141824823937020534923144862560664553508466549960742003934145621190946828464792397374998874379446674475698217877272025126333 : Int) * 1048513477177 + (1 : Int) * 51785327250532912170131845665505295577371130170353974710382511811167906384649520331383278049411753972319729553889821403244634894314786528033582922103317269053440) * (51785327250532912170131845665505295577371130170353974710382511811167906384649520331383278049411753972319729553889821403244634894314786528033582922103317269053440 : Int) = (-2459424049437761731127011473386530261772898593456083009143275432568258625947354183632681318938947856264877356893846215740146748149813282217765727708259603207613 : Int) * 51785327250532912170131845665505295577371130170353974710382511811167906384649520331383278049411753972319729553889821403244634894314786528033582922103317269053440 * 1048513477177 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G015082F01LogY * q11EdgeS000G015082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G015082F01LogY) * q11EdgeS000G015082F01LogP6) / ((1 : Rat) - (q11EdgeS000G015082F01LogY ^ 2))))) + ((q11EdgeS000G015082F01LogUp - q11EdgeS000G015082F01LogDown) / q11EdgeS000G015082F01LogDown)) = N3.frac (-2459424049437761731127011473386530261772898593456083009143275432568258625947354183632681318938947856264877356893846215740146748149813282217765727708259603207613) (51785327250532912170131845665505295577371130170353974710382511811167906384649520331383278049411753972319729553889821403244634894314786528033582922103317269053440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G015082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (51785327250532912170131845665505295577371130170353974710382511811167906384649520331383278049411753972319729553889821403244634894314786528033582922103317269053440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (4938633656552592484486755911398438985573876397166631194151164227597036970581962617052390866223502537948582606686575069736922730857351925662382404527980544000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2459424049437761731127011473386530261772898593456083009143275432568258625947354183632681318938947856264877356893846215740146748149813282217765727708259603207613 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 51785327250532912170131845665505295577371130170353974710382511811167906384649520331383278049411753972319729553889821403244634894314786528033582922103317269053440) * (4938633656552592484486755911398438985573876397166631194151164227597036970581962617052390866223502537948582606686575069736922730857351925662382404527980544000000000000000000000 : Int) = (13458251024521466150567953069072982985727245675666191430002726495695855969916314959963473410344166749584194690831980802424064632876211177329849390929180775947606100037975775443 : Int) * 51785327250532912170131845665505295577371130170353974710382511811167906384649520331383278049411753972319729553889821403244634894314786528033582922103317269053440 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G015082F01LogY * q11EdgeS000G015082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G015082F01LogY) * q11EdgeS000G015082F01LogP6) / ((1 : Rat) - (q11EdgeS000G015082F01LogY ^ 2))))) + ((q11EdgeS000G015082F01LogUp - q11EdgeS000G015082F01LogDown) / q11EdgeS000G015082F01LogDown)) + ((q11EdgeS000G015082F01LogK : Rat) * L2.hi)) = N3.frac (13458251024521466150567953069072982985727245675666191430002726495695855969916314959963473410344166749584194690831980802424064632876211177329849390929180775947606100037975775443) (4938633656552592484486755911398438985573876397166631194151164227597036970581962617052390866223502537948582606686575069736922730857351925662382404527980544000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (4938633656552592484486755911398438985573876397166631194151164227597036970581962617052390866223502537948582606686575069736922730857351925662382404527980544000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2996274783684 : Int) * 4938633656552592484486755911398438985573876397166631194151164227597036970581962617052390866223502537948582606686575069736922730857351925662382404527980544000000000000000000000 ≤ (13458251024516756021608671691772218581419706578731996109875713818909747101669531543629327054715829167930016111303687680419365705544658940529824589540442104949143009934024009517 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2797101481041747709377757236016270904111793064859648039322433239344082758432380313234696655557320025200665906589099029403967439583326778199875996359412452770877069902785544192 rfl
  have hInt115 : (13458251024516756021608671691772218581419706578731996109875713818909747101669531543629327054715829167930016111303687680419365705544658940529824589540442104949143009934024009517 : Int) * 1099511627776 < ((2996274783684 : Int)+1) * 4938633656552592484486755911398438985573876397166631194151164227597036970581962617052390866223502537948582606686575069736922730857351925662382404527980544000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2141532175510844775108998675382168081462083332306983154828730988252954212149582303817694210666182512747916700097476040332955291274025147462506408168568091229122930097214455807 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G015082F01LogY * q11EdgeS000G015082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G015082F01LogY) * q11EdgeS000G015082F01LogP6) / ((1 : Rat) - (q11EdgeS000G015082F01LogY ^ 2))))) + ((q11EdgeS000G015082F01LogK : Rat) * L2.lo))) = N3.frac (2996274783684) 1099511627776 := root129_rdn_cert (2996274783684 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4938633656552592484486755911398438985573876397166631194151164227597036970581962617052390866223502537948582606686575069736922730857351925662382404527980544000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2996274783686 : Int)-1) * 4938633656552592484486755911398438985573876397166631194151164227597036970581962617052390866223502537948582606686575069736922730857351925662382404527980544000000000000000000000 < (13458251024521466150567953069072982985727245675666191430002726495695855969916314959963473410344166749584194690831980802424064632876211177329849390929180775947606100037975775443 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3037309383543499204057688633879130497416064257266140166452798922916999157529983904513939466755022176597124122154005870783180637495053624640655096830507303221840273388777504767 rfl
  have hInt119 : (13458251024521466150567953069072982985727245675666191430002726495695855969916314959963473410344166749584194690831980802424064632876211177329849390929180775947606100037975775443 : Int) * 1099511627776 ≤ (2996274783686 : Int) * 4938633656552592484486755911398438985573876397166631194151164227597036970581962617052390866223502537948582606686575069736922730857351925662382404527980544000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1901324273009093280429067277519308488157812139900491027698365304680037813051978712538451399468480361351458484532569198953742093362298301021727307697473240778159726611222495232 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G015082F01LogY * q11EdgeS000G015082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G015082F01LogY) * q11EdgeS000G015082F01LogP6) / ((1 : Rat) - (q11EdgeS000G015082F01LogY ^ 2))))) + ((q11EdgeS000G015082F01LogUp - q11EdgeS000G015082F01LogDown) / q11EdgeS000G015082F01LogDown)) + ((q11EdgeS000G015082F01LogK : Rat) * L2.hi))) = N3.frac (2996274783686) 1099511627776 := root129_rup_cert (2996274783686 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G015082F01LogPositive.lo = N3.frac (749068695921) (274877906944) := rfl
  have hBridge122 : q11EdgeS000G015082F01LogPositive.hi = N3.frac (1498137391843) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2996274783684 : Int) * 274877906944 = (749068695921 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G015082F01LogY * q11EdgeS000G015082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G015082F01LogY) * q11EdgeS000G015082F01LogP6) / ((1 : Rat) - (q11EdgeS000G015082F01LogY ^ 2))))) + ((q11EdgeS000G015082F01LogK : Rat) * L2.lo))) = q11EdgeS000G015082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2996274783686 : Int) * 549755813888 = (1498137391843 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G015082F01LogY * q11EdgeS000G015082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G015082F01LogY) * q11EdgeS000G015082F01LogP6) / ((1 : Rat) - (q11EdgeS000G015082F01LogY ^ 2))))) + ((q11EdgeS000G015082F01LogUp - q11EdgeS000G015082F01LogDown) / q11EdgeS000G015082F01LogDown)) + ((q11EdgeS000G015082F01LogK : Rat) * L2.hi))) = q11EdgeS000G015082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G015082F01LogValue : QI := ⟨((749068695921 : Rat) / 274877906944), ((1498137391843 : Rat) / 549755813888)⟩
theorem q11EdgeS000G015082F01LogValue_exact : logI q11EdgeS000G015082F01LogArgument = q11EdgeS000G015082F01LogValue := by
  refine q11LogI082_exact q11EdgeS000G015082F01LogArgument q11EdgeS000G015082F01LogK q11EdgeS000G015082F01LogPositive q11EdgeS000G015082F01LogValue q11EdgeS000G015082F01LogK_exact q11EdgeS000G015082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082F01LogArgument = N3.frac (381554820679239354351020824337309670302287241) (25007067809707036093241710360074456025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25007067809707036093241710360074456025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25007067809707036093241710360074456024999999 rfl
  have hInt7 : (0 : Int) * 25007067809707036093241710360074456025000000 < (381554820679239354351020824337309670302287241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 381554820679239354351020824337309670302287240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G015082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G015082F01LogPositive.lo = N3.frac (749068695921) (274877906944) := rfl
  have hBridge10 : q11EdgeS000G015082F01LogPositive.hi = N3.frac (1498137391843) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G015082F01LogValue.lo = N3.frac (749068695921) (274877906944) := rfl
  have hBridge12 : q11EdgeS000G015082F01LogValue.hi = N3.frac (1498137391843) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (749068695921 : Int) * 274877906944 = (749068695921 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS000G015082F01LogPositive.lo = q11EdgeS000G015082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1498137391843 : Int) * 549755813888 = (1498137391843 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G015082F01LogPositive.hi = q11EdgeS000G015082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G015082F01AtanMagnitude : Rat := ((19532953945535965200829 : Rat) / 136128030950000000000)
def q11EdgeS000G015082F01AtanReduced : Rat := ((136128030950000000000 : Rat) / 19532953945535965200829)
def q11EdgeS000G015082F01AtanRatio : Rat := ((136128030950000000000 : Rat) / 19532953945535965200829)
def q11EdgeS000G015082F01AtanDown : Rat := ((3831329181 : Rat) / 549755813888)
def q11EdgeS000G015082F01AtanUp : Rat := ((7662658363 : Rat) / 1099511627776)
def q11EdgeS000G015082F01AtanIndex : Nat := 0
theorem q11EdgeS000G015082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G015082F01AtanArgument = q11EdgeS000G015082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G015082F01AtanArgument = N3.frac (19532953945535965200829) (136128030950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (136128030950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136128030949999999999 rfl
  have hInt5 : (0 : Int) * 136128030950000000000 ≤ (19532953945535965200829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19532953945535965200829 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G015082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G015082F01AtanMagnitude = N3.frac (19532953945535965200829) (136128030950000000000) := rfl
  have hInt8 : (136128030950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (136128030950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19532953945535965200829 : Int) * 136128030950000000000 = (19532953945535965200829 : Int) * 136128030950000000000 := rfl
  have hBridge11 : q11EdgeS000G015082F01AtanArgument = q11EdgeS000G015082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G015082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G015082F01AtanMagnitude = q11EdgeS000G015082F01AtanReduced := by
  have hBridge1 : q11EdgeS000G015082F01AtanMagnitude = N3.frac (19532953945535965200829) (136128030950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (136128030950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136128030949999999999 rfl
  have hInt5 : (1 : Int) * 136128030950000000000 < (19532953945535965200829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19396825914585965200828 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G015082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (136128030950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19532953945535965200829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19532953945535965200829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 136128030950000000000 * (19532953945535965200829 : Int) = (136128030950000000000 : Int) * 1 * (19532953945535965200829 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G015082F01AtanMagnitude) = N3.frac (136128030950000000000) (19532953945535965200829) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G015082F01AtanReduced = N3.frac (136128030950000000000) (19532953945535965200829) := rfl
  have hInt14 : (19532953945535965200829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19532953945535965200829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (136128030950000000000 : Int) * 19532953945535965200829 = (136128030950000000000 : Int) * 19532953945535965200829 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G015082F01AtanMagnitude) = q11EdgeS000G015082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G015082F01AtanIndex_exact : atIdx q11EdgeS000G015082F01AtanReduced = q11EdgeS000G015082F01AtanIndex := by
  have hBridge1 : q11EdgeS000G015082F01AtanReduced = N3.frac (136128030950000000000) (19532953945535965200829) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (19532953945535965200829 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19532953945535965200828 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (136128030950000000000 : Int) * 8 < (1 : Int) * 19532953945535965200829 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18443929697935965200828 rfl
  have hBridge13 : q11EdgeS000G015082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G015082F01AtanIndex]
theorem q11EdgeS000G015082F01AtanRatio_exact : (q11EdgeS000G015082F01AtanReduced - (q11EdgeS000G015082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G015082F01AtanReduced * ((q11EdgeS000G015082F01AtanIndex : Rat) / 4)) = q11EdgeS000G015082F01AtanRatio := by
  have hBridge1 : q11EdgeS000G015082F01AtanReduced = N3.frac (136128030950000000000) (19532953945535965200829) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G015082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G015082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G015082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G015082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19532953945535965200829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19532953945535965200829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((136128030950000000000 : Int) * 1 - (0 : Int) * 19532953945535965200829) * (19532953945535965200829 : Int) = (136128030950000000000 : Int) * 19532953945535965200829 * 1 := rfl
  have hBridge16 : (q11EdgeS000G015082F01AtanReduced - ((q11EdgeS000G015082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (136128030950000000000) (19532953945535965200829) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19532953945535965200829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (136128030950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19532953945535965200829 * 1 := rfl
  have hBridge22 : (q11EdgeS000G015082F01AtanReduced * ((q11EdgeS000G015082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G015082F01AtanReduced * ((q11EdgeS000G015082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19532953945535965200829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19532953945535965200829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (136128030950000000000 : Int) * 1 * (19532953945535965200829 : Int) = (136128030950000000000 : Int) * 19532953945535965200829 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G015082F01AtanReduced - ((q11EdgeS000G015082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G015082F01AtanReduced * ((q11EdgeS000G015082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (136128030950000000000) (19532953945535965200829) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G015082F01AtanRatio = N3.frac (136128030950000000000) (19532953945535965200829) := rfl
  have hInt35 : (19532953945535965200829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (19532953945535965200829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (136128030950000000000 : Int) * 19532953945535965200829 = (136128030950000000000 : Int) * 19532953945535965200829 := rfl
  have hBridge38 : ((q11EdgeS000G015082F01AtanReduced - ((q11EdgeS000G015082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G015082F01AtanReduced * ((q11EdgeS000G015082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G015082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G015082F01AtanDown_exact : rdn q11EdgeS000G015082F01AtanRatio = q11EdgeS000G015082F01AtanDown := by
  have hBridge1 : q11EdgeS000G015082F01AtanRatio = N3.frac (136128030950000000000) (19532953945535965200829) := rfl
  have hInt2 : 0 < (19532953945535965200829 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (7662658362 : Int) * 19532953945535965200829 ≤ (136128030950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10454151349326653817902 rfl
  have hInt4 : (136128030950000000000 : Int) * 1099511627776 < ((7662658362 : Int)+1) * 19532953945535965200829 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9078802596209311382926 rfl
  have hBridge5 : (rdn q11EdgeS000G015082F01AtanRatio) = N3.frac (7662658362) 1099511627776 := root129_rdn_cert (7662658362 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G015082F01AtanDown = N3.frac (3831329181) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7662658362 : Int) * 549755813888 = (3831329181 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G015082F01AtanRatio) = q11EdgeS000G015082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G015082F01AtanUp_exact : rup q11EdgeS000G015082F01AtanRatio = q11EdgeS000G015082F01AtanUp := by
  have hBridge1 : q11EdgeS000G015082F01AtanRatio = N3.frac (136128030950000000000) (19532953945535965200829) := rfl
  have hInt2 : 0 < (19532953945535965200829 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((7662658363 : Int)-1) * 19532953945535965200829 < (136128030950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10454151349326653817901 rfl
  have hInt4 : (136128030950000000000 : Int) * 1099511627776 ≤ (7662658363 : Int) * 19532953945535965200829 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9078802596209311382927 rfl
  have hBridge5 : (rup q11EdgeS000G015082F01AtanRatio) = N3.frac (7662658363) 1099511627776 := root129_rup_cert (7662658363 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G015082F01AtanUp = N3.frac (7662658363) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7662658363 : Int) * 1099511627776 = (7662658363 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G015082F01AtanRatio) = q11EdgeS000G015082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G015082F01AtanH0 : Rat := ((970849715145429138433638908425723600786591785987859767040000593185069895106275014477036570015734557244232237802490342693 : Rat) / (385 * 2 ^ 390))
def q11EdgeS000G015082F01AtanH1 : Rat := ((3212230644837926578966450800671318558828044294722417020658660863580407754038905281107740850179081 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS000G015082F01AtanH2 : Rat := ((2125664131176300718871407258459318248925818555363449112014214765364155413 : Rat) / (385 * 2 ^ 234))
def q11EdgeS000G015082F01AtanH3 : Rat := ((1004744420616221162658409063625088117332905598391 : Rat) / (77 * 2 ^ 156))
def q11EdgeS000G015082F01AtanH4 : Rat := ((3324413892190591591265135 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G015082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G015082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G015082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G015082F01AtanP1 : Rat := ((14679083293182130761 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G015082F01AtanP2 : Rat := ((215475486328178749070906123560102439121 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G015082F01AtanP3 : Rat := ((3162982611450263304906173642034805570713182191928063901081 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G015082F01AtanP4 : Rat := ((46429685208365147009552382210723013416581143535477393453542018075293511252641 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G015082F01AtanP5 : Rat := ((681545216449818327211399272908501241335352958044236292713442937370535022997478967729618568589801 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G015082F01AtanP6 : Rat := ((10004459000336727328781973476350287246805212631139131409766355686120384123667035179034413416923212301431684152968561 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G015082F01AtanH6_exact : hsum (-q11EdgeS000G015082F01AtanDown ^ 2) 6 0 = q11EdgeS000G015082F01AtanH6 := by
  have hBridge1 : q11EdgeS000G015082F01AtanDown = N3.frac (3831329181) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3831329181 : Int) * (3831329181 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14679083293182130761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G015082F01AtanDown * q11EdgeS000G015082F01AtanDown) = N3.frac (14679083293182130761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082F01AtanDown ^ 2) = (q11EdgeS000G015082F01AtanDown * q11EdgeS000G015082F01AtanDown) := pow_two q11EdgeS000G015082F01AtanDown
  have hBridge8 : (q11EdgeS000G015082F01AtanDown ^ 2) = N3.frac (14679083293182130761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082F01AtanDown ^ 2)) = N3.frac (-14679083293182130761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14679083293182130761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G015082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G015082F01AtanH5_exact : hsum (-q11EdgeS000G015082F01AtanDown ^ 2) 5 1 = q11EdgeS000G015082F01AtanH5 := by
  have hBridge1 : q11EdgeS000G015082F01AtanDown = N3.frac (3831329181) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3831329181 : Int) * (3831329181 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14679083293182130761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G015082F01AtanDown * q11EdgeS000G015082F01AtanDown) = N3.frac (14679083293182130761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082F01AtanDown ^ 2) = (q11EdgeS000G015082F01AtanDown * q11EdgeS000G015082F01AtanDown) := pow_two q11EdgeS000G015082F01AtanDown
  have hBridge8 : (q11EdgeS000G015082F01AtanDown ^ 2) = N3.frac (14679083293182130761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082F01AtanDown ^ 2)) = N3.frac (-14679083293182130761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14679083293182130761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-14679083293182130761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G015082F01AtanDown ^ 2)) * q11EdgeS000G015082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G015082F01AtanDown ^ 2)) * q11EdgeS000G015082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G015082F01AtanDown ^ 2)) * q11EdgeS000G015082F01AtanH6)) = q11EdgeS000G015082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082F01AtanDown ^ 2) 5 0 q11EdgeS000G015082F01AtanH6 q11EdgeS000G015082F01AtanH5 q11EdgeS000G015082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ecdee7aabf1673c0 : q11EdgeS000G015082F01AtanH4 = N3.frac (3324413892190591591265135) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G015082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082F01AtanH4_exact : hsum (-q11EdgeS000G015082F01AtanDown ^ 2) 4 2 = q11EdgeS000G015082F01AtanH4 := by
  have hBridge1 : q11EdgeS000G015082F01AtanDown = N3.frac (3831329181) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3831329181 : Int) * (3831329181 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14679083293182130761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G015082F01AtanDown * q11EdgeS000G015082F01AtanDown) = N3.frac (14679083293182130761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082F01AtanDown ^ 2) = (q11EdgeS000G015082F01AtanDown * q11EdgeS000G015082F01AtanDown) := pow_two q11EdgeS000G015082F01AtanDown
  have hBridge8 : (q11EdgeS000G015082F01AtanDown ^ 2) = N3.frac (14679083293182130761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082F01AtanDown ^ 2)) = N3.frac (-14679083293182130761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14679083293182130761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082F01AtanH4 = N3.frac (3324413892190591591265135) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ecdee7aabf1673c0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14679083293182130761 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-14679083293182130761 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G015082F01AtanDown ^ 2)) * q11EdgeS000G015082F01AtanH5) = N3.frac (-14679083293182130761) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-14679083293182130761 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324413892190591591265135 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G015082F01AtanDown ^ 2)) * q11EdgeS000G015082F01AtanH5)) = N3.frac (3324413892190591591265135) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324413892190591591265135 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324413892190591591265135 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G015082F01AtanDown ^ 2)) * q11EdgeS000G015082F01AtanH5)) = q11EdgeS000G015082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082F01AtanDown ^ 2) 4 1 q11EdgeS000G015082F01AtanH5 q11EdgeS000G015082F01AtanH4 q11EdgeS000G015082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e0480a7eb6c25705 : q11EdgeS000G015082F01AtanH3 = N3.frac (1004744420616221162658409063625088117332905598391) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G015082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082F01AtanH3_exact : hsum (-q11EdgeS000G015082F01AtanDown ^ 2) 3 3 = q11EdgeS000G015082F01AtanH3 := by
  have hBridge1 : q11EdgeS000G015082F01AtanDown = N3.frac (3831329181) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3831329181 : Int) * (3831329181 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14679083293182130761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G015082F01AtanDown * q11EdgeS000G015082F01AtanDown) = N3.frac (14679083293182130761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082F01AtanDown ^ 2) = (q11EdgeS000G015082F01AtanDown * q11EdgeS000G015082F01AtanDown) := pow_two q11EdgeS000G015082F01AtanDown
  have hBridge8 : (q11EdgeS000G015082F01AtanDown ^ 2) = N3.frac (14679083293182130761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082F01AtanDown ^ 2)) = N3.frac (-14679083293182130761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14679083293182130761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082F01AtanH3 = N3.frac (1004744420616221162658409063625088117332905598391) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e0480a7eb6c25705
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082F01AtanH4 = N3.frac (3324413892190591591265135) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ecdee7aabf1673c0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14679083293182130761 : Int) * (3324413892190591591265135 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-5422149824941943803465552479494097221146415 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G015082F01AtanDown ^ 2)) * q11EdgeS000G015082F01AtanH4) = N3.frac (-5422149824941943803465552479494097221146415) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-5422149824941943803465552479494097221146415 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004744420616221162658409063625088117332905598391 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G015082F01AtanDown ^ 2)) * q11EdgeS000G015082F01AtanH4)) = N3.frac (1004744420616221162658409063625088117332905598391) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004744420616221162658409063625088117332905598391 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004744420616221162658409063625088117332905598391 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G015082F01AtanDown ^ 2)) * q11EdgeS000G015082F01AtanH4)) = q11EdgeS000G015082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082F01AtanDown ^ 2) 3 2 q11EdgeS000G015082F01AtanH4 q11EdgeS000G015082F01AtanH3 q11EdgeS000G015082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e050c6ca1b335460 : q11EdgeS000G015082F01AtanH2 = N3.frac (2125664131176300718871407258459318248925818555363449112014214765364155413) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G015082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082F01AtanH2_exact : hsum (-q11EdgeS000G015082F01AtanDown ^ 2) 2 4 = q11EdgeS000G015082F01AtanH2 := by
  have hBridge1 : q11EdgeS000G015082F01AtanDown = N3.frac (3831329181) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3831329181 : Int) * (3831329181 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14679083293182130761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G015082F01AtanDown * q11EdgeS000G015082F01AtanDown) = N3.frac (14679083293182130761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082F01AtanDown ^ 2) = (q11EdgeS000G015082F01AtanDown * q11EdgeS000G015082F01AtanDown) := pow_two q11EdgeS000G015082F01AtanDown
  have hBridge8 : (q11EdgeS000G015082F01AtanDown ^ 2) = N3.frac (14679083293182130761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082F01AtanDown ^ 2)) = N3.frac (-14679083293182130761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14679083293182130761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082F01AtanH2 = N3.frac (2125664131176300718871407258459318248925818555363449112014214765364155413) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e050c6ca1b335460
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082F01AtanH3 = N3.frac (1004744420616221162658409063625088117332905598391) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e0480a7eb6c25705
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-14679083293182130761 : Int) * (1004744420616221162658409063625088117332905598391 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-14748727038585531699509424401118085824601613005989395168539113205551 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G015082F01AtanDown ^ 2)) * q11EdgeS000G015082F01AtanH3) = N3.frac (-14748727038585531699509424401118085824601613005989395168539113205551) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-14748727038585531699509424401118085824601613005989395168539113205551 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2125664131176300718871407258459318248925818555363449112014214765364155413 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G015082F01AtanDown ^ 2)) * q11EdgeS000G015082F01AtanH3)) = N3.frac (2125664131176300718871407258459318248925818555363449112014214765364155413) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2125664131176300718871407258459318248925818555363449112014214765364155413 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2125664131176300718871407258459318248925818555363449112014214765364155413 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G015082F01AtanDown ^ 2)) * q11EdgeS000G015082F01AtanH3)) = q11EdgeS000G015082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082F01AtanDown ^ 2) 2 3 q11EdgeS000G015082F01AtanH3 q11EdgeS000G015082F01AtanH2 q11EdgeS000G015082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1bfe4309d6ab44f6 : q11EdgeS000G015082F01AtanH1 = N3.frac (3212230644837926578966450800671318558828044294722417020658660863580407754038905281107740850179081) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G015082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082F01AtanH1_exact : hsum (-q11EdgeS000G015082F01AtanDown ^ 2) 1 5 = q11EdgeS000G015082F01AtanH1 := by
  have hBridge1 : q11EdgeS000G015082F01AtanDown = N3.frac (3831329181) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3831329181 : Int) * (3831329181 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14679083293182130761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G015082F01AtanDown * q11EdgeS000G015082F01AtanDown) = N3.frac (14679083293182130761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082F01AtanDown ^ 2) = (q11EdgeS000G015082F01AtanDown * q11EdgeS000G015082F01AtanDown) := pow_two q11EdgeS000G015082F01AtanDown
  have hBridge8 : (q11EdgeS000G015082F01AtanDown ^ 2) = N3.frac (14679083293182130761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082F01AtanDown ^ 2)) = N3.frac (-14679083293182130761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14679083293182130761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082F01AtanH1 = N3.frac (3212230644837926578966450800671318558828044294722417020658660863580407754038905281107740850179081) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1bfe4309d6ab44f6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082F01AtanH2 = N3.frac (2125664131176300718871407258459318248925818555363449112014214765364155413) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e050c6ca1b335460
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-14679083293182130761 : Int) * (2125664131176300718871407258459318248925818555363449112014214765364155413 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-31202800834866545145770707578142007893101117672603048169059811159126811962057025076491959293 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G015082F01AtanDown ^ 2)) * q11EdgeS000G015082F01AtanH2) = N3.frac (-31202800834866545145770707578142007893101117672603048169059811159126811962057025076491959293) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-31202800834866545145770707578142007893101117672603048169059811159126811962057025076491959293 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3212230644837926578966450800671318558828044294722417020658660863580407754038905281107740850179081 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G015082F01AtanDown ^ 2)) * q11EdgeS000G015082F01AtanH2)) = N3.frac (3212230644837926578966450800671318558828044294722417020658660863580407754038905281107740850179081) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3212230644837926578966450800671318558828044294722417020658660863580407754038905281107740850179081 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3212230644837926578966450800671318558828044294722417020658660863580407754038905281107740850179081 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G015082F01AtanDown ^ 2)) * q11EdgeS000G015082F01AtanH2)) = q11EdgeS000G015082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082F01AtanDown ^ 2) 1 4 q11EdgeS000G015082F01AtanH2 q11EdgeS000G015082F01AtanH1 q11EdgeS000G015082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7965402818d3892f : q11EdgeS000G015082F01AtanH0 = N3.frac (970849715145429138433638908425723600786591785987859767040000593185069895106275014477036570015734557244232237802490342693) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G015082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082F01AtanH0_exact : hsum (-q11EdgeS000G015082F01AtanDown ^ 2) 0 6 = q11EdgeS000G015082F01AtanH0 := by
  have hBridge1 : q11EdgeS000G015082F01AtanDown = N3.frac (3831329181) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3831329181 : Int) * (3831329181 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14679083293182130761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G015082F01AtanDown * q11EdgeS000G015082F01AtanDown) = N3.frac (14679083293182130761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082F01AtanDown ^ 2) = (q11EdgeS000G015082F01AtanDown * q11EdgeS000G015082F01AtanDown) := pow_two q11EdgeS000G015082F01AtanDown
  have hBridge8 : (q11EdgeS000G015082F01AtanDown ^ 2) = N3.frac (14679083293182130761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082F01AtanDown ^ 2)) = N3.frac (-14679083293182130761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14679083293182130761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082F01AtanH0 = N3.frac (970849715145429138433638908425723600786591785987859767040000593185069895106275014477036570015734557244232237802490342693) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7965402818d3892f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082F01AtanH1 = N3.frac (3212230644837926578966450800671318558828044294722417020658660863580407754038905281107740850179081) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1bfe4309d6ab44f6
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-14679083293182130761 : Int) * (3212230644837926578966450800671318558828044294722417020658660863580407754038905281107740850179081 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-15717533730829356916639641815043370572989636408838858245356295544689343416254988210950504629764145243075878669603547 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G015082F01AtanDown ^ 2)) * q11EdgeS000G015082F01AtanH1) = N3.frac (-15717533730829356916639641815043370572989636408838858245356295544689343416254988210950504629764145243075878669603547) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-15717533730829356916639641815043370572989636408838858245356295544689343416254988210950504629764145243075878669603547 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970849715145429138433638908425723600786591785987859767040000593185069895106275014477036570015734557244232237802490342693 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G015082F01AtanDown ^ 2)) * q11EdgeS000G015082F01AtanH1)) = N3.frac (970849715145429138433638908425723600786591785987859767040000593185069895106275014477036570015734557244232237802490342693) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970849715145429138433638908425723600786591785987859767040000593185069895106275014477036570015734557244232237802490342693 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970849715145429138433638908425723600786591785987859767040000593185069895106275014477036570015734557244232237802490342693 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G015082F01AtanDown ^ 2)) * q11EdgeS000G015082F01AtanH1)) = q11EdgeS000G015082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082F01AtanDown ^ 2) 0 5 q11EdgeS000G015082F01AtanH1 q11EdgeS000G015082F01AtanH0 q11EdgeS000G015082F01AtanH1_exact hBridge33
theorem q11EdgeS000G015082F01AtanP0_exact : (q11EdgeS000G015082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G015082F01AtanP0 := by
  have hBridge1 : q11EdgeS000G015082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G015082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_49d989f3652748a6 : q11EdgeS000G015082F01AtanP1 = N3.frac (14679083293182130761) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G015082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082F01AtanP1_exact : (q11EdgeS000G015082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G015082F01AtanP1 := by
  have hBridge1 : q11EdgeS000G015082F01AtanP1 = N3.frac (14679083293182130761) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_49d989f3652748a6
  have hBridge2 : q11EdgeS000G015082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G015082F01AtanDown = N3.frac (3831329181) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3831329181 : Int) * (3831329181 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14679083293182130761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G015082F01AtanDown * q11EdgeS000G015082F01AtanDown) = N3.frac (14679083293182130761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082F01AtanDown ^ 2) = (q11EdgeS000G015082F01AtanDown * q11EdgeS000G015082F01AtanDown) := pow_two q11EdgeS000G015082F01AtanDown
  have hBridge10 : (q11EdgeS000G015082F01AtanDown ^ 2) = N3.frac (14679083293182130761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (14679083293182130761 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14679083293182130761 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082F01AtanP0 * (q11EdgeS000G015082F01AtanDown ^ 2)) = N3.frac (14679083293182130761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14679083293182130761 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (14679083293182130761 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082F01AtanP0 * (q11EdgeS000G015082F01AtanDown ^ 2)) = q11EdgeS000G015082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082F01AtanDown ^ 2) 0 q11EdgeS000G015082F01AtanP0 q11EdgeS000G015082F01AtanP1 q11EdgeS000G015082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fe06fd712292f652 : q11EdgeS000G015082F01AtanP2 = N3.frac (215475486328178749070906123560102439121) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G015082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082F01AtanP2_exact : (q11EdgeS000G015082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G015082F01AtanP2 := by
  have hBridge1 : q11EdgeS000G015082F01AtanP2 = N3.frac (215475486328178749070906123560102439121) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_fe06fd712292f652
  have hBridge2 : q11EdgeS000G015082F01AtanP1 = N3.frac (14679083293182130761) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_49d989f3652748a6
  have hBridge3 : q11EdgeS000G015082F01AtanDown = N3.frac (3831329181) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3831329181 : Int) * (3831329181 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14679083293182130761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G015082F01AtanDown * q11EdgeS000G015082F01AtanDown) = N3.frac (14679083293182130761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082F01AtanDown ^ 2) = (q11EdgeS000G015082F01AtanDown * q11EdgeS000G015082F01AtanDown) := pow_two q11EdgeS000G015082F01AtanDown
  have hBridge10 : (q11EdgeS000G015082F01AtanDown ^ 2) = N3.frac (14679083293182130761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14679083293182130761 : Int) * (14679083293182130761 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (215475486328178749070906123560102439121 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082F01AtanP1 * (q11EdgeS000G015082F01AtanDown ^ 2)) = N3.frac (215475486328178749070906123560102439121) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (215475486328178749070906123560102439121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (215475486328178749070906123560102439121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082F01AtanP1 * (q11EdgeS000G015082F01AtanDown ^ 2)) = q11EdgeS000G015082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082F01AtanDown ^ 2) 1 q11EdgeS000G015082F01AtanP1 q11EdgeS000G015082F01AtanP2 q11EdgeS000G015082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a084d13c1adb3b7e : q11EdgeS000G015082F01AtanP3 = N3.frac (3162982611450263304906173642034805570713182191928063901081) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G015082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082F01AtanP3_exact : (q11EdgeS000G015082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G015082F01AtanP3 := by
  have hBridge1 : q11EdgeS000G015082F01AtanP3 = N3.frac (3162982611450263304906173642034805570713182191928063901081) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a084d13c1adb3b7e
  have hBridge2 : q11EdgeS000G015082F01AtanP2 = N3.frac (215475486328178749070906123560102439121) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_fe06fd712292f652
  have hBridge3 : q11EdgeS000G015082F01AtanDown = N3.frac (3831329181) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3831329181 : Int) * (3831329181 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14679083293182130761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G015082F01AtanDown * q11EdgeS000G015082F01AtanDown) = N3.frac (14679083293182130761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082F01AtanDown ^ 2) = (q11EdgeS000G015082F01AtanDown * q11EdgeS000G015082F01AtanDown) := pow_two q11EdgeS000G015082F01AtanDown
  have hBridge10 : (q11EdgeS000G015082F01AtanDown ^ 2) = N3.frac (14679083293182130761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (215475486328178749070906123560102439121 : Int) * (14679083293182130761 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (3162982611450263304906173642034805570713182191928063901081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082F01AtanP2 * (q11EdgeS000G015082F01AtanDown ^ 2)) = N3.frac (3162982611450263304906173642034805570713182191928063901081) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3162982611450263304906173642034805570713182191928063901081 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (3162982611450263304906173642034805570713182191928063901081 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082F01AtanP2 * (q11EdgeS000G015082F01AtanDown ^ 2)) = q11EdgeS000G015082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082F01AtanDown ^ 2) 2 q11EdgeS000G015082F01AtanP2 q11EdgeS000G015082F01AtanP3 q11EdgeS000G015082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e9fd29b562661910 : q11EdgeS000G015082F01AtanP4 = N3.frac (46429685208365147009552382210723013416581143535477393453542018075293511252641) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G015082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082F01AtanP4_exact : (q11EdgeS000G015082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G015082F01AtanP4 := by
  have hBridge1 : q11EdgeS000G015082F01AtanP4 = N3.frac (46429685208365147009552382210723013416581143535477393453542018075293511252641) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e9fd29b562661910
  have hBridge2 : q11EdgeS000G015082F01AtanP3 = N3.frac (3162982611450263304906173642034805570713182191928063901081) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a084d13c1adb3b7e
  have hBridge3 : q11EdgeS000G015082F01AtanDown = N3.frac (3831329181) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3831329181 : Int) * (3831329181 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14679083293182130761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G015082F01AtanDown * q11EdgeS000G015082F01AtanDown) = N3.frac (14679083293182130761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082F01AtanDown ^ 2) = (q11EdgeS000G015082F01AtanDown * q11EdgeS000G015082F01AtanDown) := pow_two q11EdgeS000G015082F01AtanDown
  have hBridge10 : (q11EdgeS000G015082F01AtanDown ^ 2) = N3.frac (14679083293182130761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3162982611450263304906173642034805570713182191928063901081 : Int) * (14679083293182130761 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (46429685208365147009552382210723013416581143535477393453542018075293511252641 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082F01AtanP3 * (q11EdgeS000G015082F01AtanDown ^ 2)) = N3.frac (46429685208365147009552382210723013416581143535477393453542018075293511252641) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (46429685208365147009552382210723013416581143535477393453542018075293511252641 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (46429685208365147009552382210723013416581143535477393453542018075293511252641 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082F01AtanP3 * (q11EdgeS000G015082F01AtanDown ^ 2)) = q11EdgeS000G015082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082F01AtanDown ^ 2) 3 q11EdgeS000G015082F01AtanP3 q11EdgeS000G015082F01AtanP4 q11EdgeS000G015082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b67da06440f3edb4 : q11EdgeS000G015082F01AtanP5 = N3.frac (681545216449818327211399272908501241335352958044236292713442937370535022997478967729618568589801) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G015082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082F01AtanP5_exact : (q11EdgeS000G015082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G015082F01AtanP5 := by
  have hBridge1 : q11EdgeS000G015082F01AtanP5 = N3.frac (681545216449818327211399272908501241335352958044236292713442937370535022997478967729618568589801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b67da06440f3edb4
  have hBridge2 : q11EdgeS000G015082F01AtanP4 = N3.frac (46429685208365147009552382210723013416581143535477393453542018075293511252641) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e9fd29b562661910
  have hBridge3 : q11EdgeS000G015082F01AtanDown = N3.frac (3831329181) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3831329181 : Int) * (3831329181 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14679083293182130761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G015082F01AtanDown * q11EdgeS000G015082F01AtanDown) = N3.frac (14679083293182130761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082F01AtanDown ^ 2) = (q11EdgeS000G015082F01AtanDown * q11EdgeS000G015082F01AtanDown) := pow_two q11EdgeS000G015082F01AtanDown
  have hBridge10 : (q11EdgeS000G015082F01AtanDown ^ 2) = N3.frac (14679083293182130761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (46429685208365147009552382210723013416581143535477393453542018075293511252641 : Int) * (14679083293182130761 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (681545216449818327211399272908501241335352958044236292713442937370535022997478967729618568589801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082F01AtanP4 * (q11EdgeS000G015082F01AtanDown ^ 2)) = N3.frac (681545216449818327211399272908501241335352958044236292713442937370535022997478967729618568589801) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (681545216449818327211399272908501241335352958044236292713442937370535022997478967729618568589801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (681545216449818327211399272908501241335352958044236292713442937370535022997478967729618568589801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082F01AtanP4 * (q11EdgeS000G015082F01AtanDown ^ 2)) = q11EdgeS000G015082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082F01AtanDown ^ 2) 4 q11EdgeS000G015082F01AtanP4 q11EdgeS000G015082F01AtanP5 q11EdgeS000G015082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_afa337138954e382 : q11EdgeS000G015082F01AtanP6 = N3.frac (10004459000336727328781973476350287246805212631139131409766355686120384123667035179034413416923212301431684152968561) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G015082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082F01AtanP6_exact : (q11EdgeS000G015082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G015082F01AtanP6 := by
  have hBridge1 : q11EdgeS000G015082F01AtanP6 = N3.frac (10004459000336727328781973476350287246805212631139131409766355686120384123667035179034413416923212301431684152968561) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_afa337138954e382
  have hBridge2 : q11EdgeS000G015082F01AtanP5 = N3.frac (681545216449818327211399272908501241335352958044236292713442937370535022997478967729618568589801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b67da06440f3edb4
  have hBridge3 : q11EdgeS000G015082F01AtanDown = N3.frac (3831329181) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3831329181 : Int) * (3831329181 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14679083293182130761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G015082F01AtanDown * q11EdgeS000G015082F01AtanDown) = N3.frac (14679083293182130761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082F01AtanDown ^ 2) = (q11EdgeS000G015082F01AtanDown * q11EdgeS000G015082F01AtanDown) := pow_two q11EdgeS000G015082F01AtanDown
  have hBridge10 : (q11EdgeS000G015082F01AtanDown ^ 2) = N3.frac (14679083293182130761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (681545216449818327211399272908501241335352958044236292713442937370535022997478967729618568589801 : Int) * (14679083293182130761 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (10004459000336727328781973476350287246805212631139131409766355686120384123667035179034413416923212301431684152968561 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082F01AtanP5 * (q11EdgeS000G015082F01AtanDown ^ 2)) = N3.frac (10004459000336727328781973476350287246805212631139131409766355686120384123667035179034413416923212301431684152968561) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10004459000336727328781973476350287246805212631139131409766355686120384123667035179034413416923212301431684152968561 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (10004459000336727328781973476350287246805212631139131409766355686120384123667035179034413416923212301431684152968561 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082F01AtanP5 * (q11EdgeS000G015082F01AtanDown ^ 2)) = q11EdgeS000G015082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082F01AtanDown ^ 2) 5 q11EdgeS000G015082F01AtanP5 q11EdgeS000G015082F01AtanP6 q11EdgeS000G015082F01AtanP5_exact hBridge19
def q11EdgeS000G015082F01AtanSeries : QI := ⟨((14614517748059819443859417636952570906571411685383002086335313416212584151619070715594907585308207103746345129543614265149978160258706136607000934690755891 : Rat) / (5005 * 2 ^ 507)), ((14614517749967088913382310869355741224167600247943515952869865693153897465003626315830585761123435948387077528283365971250531445734975439044070815975697101 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS000G015082F01AtanShifted : QI := ⟨((14614517748059819443859417636952570906571411685383002086335313416212584151619070715594907585308207103746345129543614265149978160258706136607000934690755891 : Rat) / (5005 * 2 ^ 507)), ((14614517749967088913382310869355741224167600247943515952869865693153897465003626315830585761123435948387077528283365971250531445734975439044070815975697101 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS000G015082F01AtanPositive : QI := ⟨((62550495471275609906821693941420466855053722804602250736068158863708845520382744425660324819788921963092936705531441724785356760611729734568481849646771440706593613639719 : Rat) / (95462799072265625 * 2 ^ 507)), ((62550495471311988185172680765982846538655530166194327599755958318947692460367207821933388745578920635174747144802950664572005959374121201126819911884562908392835182006233 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS000G015082F01AtanValue : QI := ⟨((429861572967 : Rat) / 274877906944), ((859723145935 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_0f078b1e05bf2252 : q11EdgeS000G015082F01AtanSeries.lo = N3.frac (14614517748059819443859417636952570906571411685383002086335313416212584151619070715594907585308207103746345129543614265149978160258706136607000934690755891) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G015082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_599d4d51cff0edc9 : q11EdgeS000G015082F01AtanSeries.hi = N3.frac (14614517749967088913382310869355741224167600247943515952869865693153897465003626315830585761123435948387077528283365971250531445734975439044070815975697101) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G015082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082F01AtanSeries_exact : atser q11EdgeS000G015082F01AtanRatio = q11EdgeS000G015082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G015082F01AtanRatio q11EdgeS000G015082F01AtanDown q11EdgeS000G015082F01AtanUp q11EdgeS000G015082F01AtanH0 q11EdgeS000G015082F01AtanP6 q11EdgeS000G015082F01AtanSeries
    q11EdgeS000G015082F01AtanDown_exact q11EdgeS000G015082F01AtanUp_exact q11EdgeS000G015082F01AtanH0_exact q11EdgeS000G015082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082F01AtanDown = N3.frac (3831329181) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G015082F01AtanUp = N3.frac (7662658363) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G015082F01AtanH0 = N3.frac (970849715145429138433638908425723600786591785987859767040000593185069895106275014477036570015734557244232237802490342693) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7965402818d3892f
  have hBridge7 : q11EdgeS000G015082F01AtanP6 = N3.frac (10004459000336727328781973476350287246805212631139131409766355686120384123667035179034413416923212301431684152968561) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_afa337138954e382
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (3831329181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3831329181 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G015082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (3831329181 : Int) * (970849715145429138433638908425723600786591785987859767040000593185069895106275014477036570015734557244232237802490342693 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (3719644844002220316848489381868461602734063663190194037196216266927268022645280559177067665105433438319941916633612564430381024433 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G015082F01AtanDown * q11EdgeS000G015082F01AtanH0) = N3.frac (3719644844002220316848489381868461602734063663190194037196216266927268022645280559177067665105433438319941916633612564430381024433) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (3831329181 : Int) * (10004459000336727328781973476350287246805212631139131409766355686120384123667035179034413416923212301431684152968561 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (38330375708108192240802556166708868906416960176593143441231506932258304371934624609188107527475822526733379573243715534878541 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G015082F01AtanDown * q11EdgeS000G015082F01AtanP6) = N3.frac (38330375708108192240802556166708868906416960176593143441231506932258304371934624609188107527475822526733379573243715534878541) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (38330375708108192240802556166708868906416960176593143441231506932258304371934624609188107527475822526733379573243715534878541 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (38330375708108192240802556166708868906416960176593143441231506932258304371934624609188107527475822526733379573243715534878541 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G015082F01AtanDown * q11EdgeS000G015082F01AtanP6) / (13 : Rat)) = N3.frac (38330375708108192240802556166708868906416960176593143441231506932258304371934624609188107527475822526733379573243715534878541) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((3719644844002220316848489381868461602734063663190194037196216266927268022645280559177067665105433438319941916633612564430381024433 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (38330375708108192240802556166708868906416960176593143441231506932258304371934624609188107527475822526733379573243715534878541 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (14614517748059819443859417636952570906571411685383002086335313416212584151619070715594907585308207103746345129543614265149978160258706136607000934690755891 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G015082F01AtanDown * q11EdgeS000G015082F01AtanH0) - ((q11EdgeS000G015082F01AtanDown * q11EdgeS000G015082F01AtanP6) / (13 : Rat))) = N3.frac (14614517748059819443859417636952570906571411685383002086335313416212584151619070715594907585308207103746345129543614265149978160258706136607000934690755891) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((3719644844002220316848489381868461602734063663190194037196216266927268022645280559177067665105433438319941916633612564430381024433 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (38330375708108192240802556166708868906416960176593143441231506932258304371934624609188107527475822526733379573243715534878541 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (14614517748059819443859417666466960201814719710800970334701142474153643487595791165343167923147101470136006078618457061306361505843408408004661896547232461 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G015082F01AtanDown * q11EdgeS000G015082F01AtanH0) + ((q11EdgeS000G015082F01AtanDown * q11EdgeS000G015082F01AtanP6) / (13 : Rat))) = N3.frac (14614517748059819443859417666466960201814719710800970334701142474153643487595791165343167923147101470136006078618457061306361505843408408004661896547232461) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((7662658363 : Int) * 549755813888 - (3831329181 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G015082F01AtanUp - q11EdgeS000G015082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((14614517748059819443859417666466960201814719710800970334701142474153643487595791165343167923147101470136006078618457061306361505843408408004661896547232461 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (14614517749967088913382310869355741224167600247943515952869865693153897465003626315830585761123435948387077528283365971250531445734975439044070815975697101 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G015082F01AtanDown * q11EdgeS000G015082F01AtanH0) + ((q11EdgeS000G015082F01AtanDown * q11EdgeS000G015082F01AtanP6) / (13 : Rat))) + (q11EdgeS000G015082F01AtanUp - q11EdgeS000G015082F01AtanDown)) = N3.frac (14614517749967088913382310869355741224167600247943515952869865693153897465003626315830585761123435948387077528283365971250531445734975439044070815975697101) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G015082F01AtanSeries.lo = N3.frac (14614517748059819443859417636952570906571411685383002086335313416212584151619070715594907585308207103746345129543614265149978160258706136607000934690755891) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0f078b1e05bf2252
  have hBridge52 : q11EdgeS000G015082F01AtanSeries.hi = N3.frac (14614517749967088913382310869355741224167600247943515952869865693153897465003626315830585761123435948387077528283365971250531445734975439044070815975697101) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_599d4d51cff0edc9
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (14614517748059819443859417636952570906571411685383002086335313416212584151619070715594907585308207103746345129543614265149978160258706136607000934690755891 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (14614517748059819443859417636952570906571411685383002086335313416212584151619070715594907585308207103746345129543614265149978160258706136607000934690755891 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G015082F01AtanDown * q11EdgeS000G015082F01AtanH0) - ((q11EdgeS000G015082F01AtanDown * q11EdgeS000G015082F01AtanP6) / (13 : Rat))) = q11EdgeS000G015082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (14614517749967088913382310869355741224167600247943515952869865693153897465003626315830585761123435948387077528283365971250531445734975439044070815975697101 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (14614517749967088913382310869355741224167600247943515952869865693153897465003626315830585761123435948387077528283365971250531445734975439044070815975697101 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G015082F01AtanDown * q11EdgeS000G015082F01AtanH0) + ((q11EdgeS000G015082F01AtanDown * q11EdgeS000G015082F01AtanP6) / (13 : Rat))) + (q11EdgeS000G015082F01AtanUp - q11EdgeS000G015082F01AtanDown)) = q11EdgeS000G015082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_895fdc968cd0f450 : q11EdgeS000G015082F01AtanShifted.lo = N3.frac (14614517748059819443859417636952570906571411685383002086335313416212584151619070715594907585308207103746345129543614265149978160258706136607000934690755891) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G015082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_52e49875ad4e8902 : q11EdgeS000G015082F01AtanShifted.hi = N3.frac (14614517749967088913382310869355741224167600247943515952869865693153897465003626315830585761123435948387077528283365971250531445734975439044070815975697101) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G015082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082F01AtanShifted_exact : atanS q11EdgeS000G015082F01AtanReduced = q11EdgeS000G015082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G015082F01AtanReduced q11EdgeS000G015082F01AtanRatio q11EdgeS000G015082F01AtanIndex q11EdgeS000G015082F01AtanSeries q11EdgeS000G015082F01AtanShifted
    q11EdgeS000G015082F01AtanIndex_exact q11EdgeS000G015082F01AtanRatio_exact q11EdgeS000G015082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082F01AtanSeries.lo = N3.frac (14614517748059819443859417636952570906571411685383002086335313416212584151619070715594907585308207103746345129543614265149978160258706136607000934690755891) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0f078b1e05bf2252
  have hBridge5 : q11EdgeS000G015082F01AtanSeries.hi = N3.frac (14614517749967088913382310869355741224167600247943515952869865693153897465003626315830585761123435948387077528283365971250531445734975439044070815975697101) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_599d4d51cff0edc9
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (14614517748059819443859417636952570906571411685383002086335313416212584151619070715594907585308207103746345129543614265149978160258706136607000934690755891 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (14614517748059819443859417636952570906571411685383002086335313416212584151619070715594907585308207103746345129543614265149978160258706136607000934690755891 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G015082F01AtanSeries.lo) = N3.frac (14614517748059819443859417636952570906571411685383002086335313416212584151619070715594907585308207103746345129543614265149978160258706136607000934690755891) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (14614517749967088913382310869355741224167600247943515952869865693153897465003626315830585761123435948387077528283365971250531445734975439044070815975697101 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (14614517749967088913382310869355741224167600247943515952869865693153897465003626315830585761123435948387077528283365971250531445734975439044070815975697101 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G015082F01AtanSeries.hi) = N3.frac (14614517749967088913382310869355741224167600247943515952869865693153897465003626315830585761123435948387077528283365971250531445734975439044070815975697101) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G015082F01AtanShifted.lo = N3.frac (14614517748059819443859417636952570906571411685383002086335313416212584151619070715594907585308207103746345129543614265149978160258706136607000934690755891) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_895fdc968cd0f450
  have hBridge17 : q11EdgeS000G015082F01AtanShifted.hi = N3.frac (14614517749967088913382310869355741224167600247943515952869865693153897465003626315830585761123435948387077528283365971250531445734975439044070815975697101) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_52e49875ad4e8902
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (14614517748059819443859417636952570906571411685383002086335313416212584151619070715594907585308207103746345129543614265149978160258706136607000934690755891 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (14614517748059819443859417636952570906571411685383002086335313416212584151619070715594907585308207103746345129543614265149978160258706136607000934690755891 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G015082F01AtanSeries.lo) = q11EdgeS000G015082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (14614517749967088913382310869355741224167600247943515952869865693153897465003626315830585761123435948387077528283365971250531445734975439044070815975697101 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (14614517749967088913382310869355741224167600247943515952869865693153897465003626315830585761123435948387077528283365971250531445734975439044070815975697101 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G015082F01AtanSeries.hi) = q11EdgeS000G015082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G015082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_8adce9ade1be2421 : q11EdgeS000G015082F01AtanPositive.lo = N3.frac (62550495471275609906821693941420466855053722804602250736068158863708845520382744425660324819788921963092936705531441724785356760611729734568481849646771440706593613639719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G015082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_982888d32172f76b : q11EdgeS000G015082F01AtanPositive.hi = N3.frac (62550495471311988185172680765982846538655530166194327599755958318947692460367207821933388745578920635174747144802950664572005959374121201126819911884562908392835182006233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G015082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082F01AtanPositive_exact : atanP q11EdgeS000G015082F01AtanMagnitude = q11EdgeS000G015082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G015082F01AtanMagnitude q11EdgeS000G015082F01AtanReduced q11EdgeS000G015082F01AtanShifted q11EdgeS000G015082F01AtanPositive
    q11EdgeS000G015082F01AtanReduced_exact q11EdgeS000G015082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082F01AtanMagnitude = N3.frac (19532953945535965200829) (136128030950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (136128030950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136128030949999999999 rfl
  have hInt7 : (1 : Int) * 136128030950000000000 < (19532953945535965200829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19396825914585965200828 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G015082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G015082F01AtanShifted.lo = N3.frac (14614517748059819443859417636952570906571411685383002086335313416212584151619070715594907585308207103746345129543614265149978160258706136607000934690755891) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_895fdc968cd0f450
  have hBridge24 : q11EdgeS000G015082F01AtanShifted.hi = N3.frac (14614517749967088913382310869355741224167600247943515952869865693153897465003626315830585761123435948387077528283365971250531445734975439044070815975697101) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_52e49875ad4e8902
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (14614517749967088913382310869355741224167600247943515952869865693153897465003626315830585761123435948387077528283365971250531445734975439044070815975697101 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (62550495471275609906821693941420466855053722804602250736068158863708845520382744425660324819788921963092936705531441724785356760611729734568481849646771440706593613639719 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G015082F01AtanShifted.hi) = N3.frac (62550495471275609906821693941420466855053722804602250736068158863708845520382744425660324819788921963092936705531441724785356760611729734568481849646771440706593613639719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (14614517748059819443859417636952570906571411685383002086335313416212584151619070715594907585308207103746345129543614265149978160258706136607000934690755891 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (62550495471311988185172680765982846538655530166194327599755958318947692460367207821933388745578920635174747144802950664572005959374121201126819911884562908392835182006233 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G015082F01AtanShifted.lo) = N3.frac (62550495471311988185172680765982846538655530166194327599755958318947692460367207821933388745578920635174747144802950664572005959374121201126819911884562908392835182006233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G015082F01AtanPositive.lo = N3.frac (62550495471275609906821693941420466855053722804602250736068158863708845520382744425660324819788921963092936705531441724785356760611729734568481849646771440706593613639719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8adce9ade1be2421
  have hBridge46 : q11EdgeS000G015082F01AtanPositive.hi = N3.frac (62550495471311988185172680765982846538655530166194327599755958318947692460367207821933388745578920635174747144802950664572005959374121201126819911884562908392835182006233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_982888d32172f76b
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (62550495471275609906821693941420466855053722804602250736068158863708845520382744425660324819788921963092936705531441724785356760611729734568481849646771440706593613639719 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (62550495471275609906821693941420466855053722804602250736068158863708845520382744425660324819788921963092936705531441724785356760611729734568481849646771440706593613639719 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G015082F01AtanShifted.hi) = q11EdgeS000G015082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (62550495471311988185172680765982846538655530166194327599755958318947692460367207821933388745578920635174747144802950664572005959374121201126819911884562908392835182006233 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (62550495471311988185172680765982846538655530166194327599755958318947692460367207821933388745578920635174747144802950664572005959374121201126819911884562908392835182006233 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G015082F01AtanShifted.lo) = q11EdgeS000G015082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G015082F01AtanValue_exact : atanI q11EdgeS000G015082F01AtanArgument = q11EdgeS000G015082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G015082F01AtanArgument q11EdgeS000G015082F01AtanMagnitude q11EdgeS000G015082F01AtanPositive q11EdgeS000G015082F01AtanValue
    q11EdgeS000G015082F01AtanMagnitude_exact q11EdgeS000G015082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082F01AtanArgument = N3.frac (19532953945535965200829) (136128030950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (136128030950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136128030949999999999 rfl
  have hInt7 : (0 : Int) * 136128030950000000000 ≤ (19532953945535965200829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19532953945535965200829 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G015082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G015082F01AtanPositive.lo = N3.frac (62550495471275609906821693941420466855053722804602250736068158863708845520382744425660324819788921963092936705531441724785356760611729734568481849646771440706593613639719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8adce9ade1be2421
  have hBridge10 : q11EdgeS000G015082F01AtanPositive.hi = N3.frac (62550495471311988185172680765982846538655530166194327599755958318947692460367207821933388745578920635174747144802950664572005959374121201126819911884562908392835182006233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_982888d32172f76b
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1719446291868 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (62550495471275609906821693941420466855053722804602250736068158863708845520382744425660324819788921963092936705531441724785356760611729734568481849646771440706593613639719 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4792827839552690588429320026377724461056748791290476982392298595144992457156778138085806191015332811267592130692508680958123640266981369773618427705011749133473697234944 rfl
  have hInt13 : (62550495471275609906821693941420466855053722804602250736068158863708845520382744425660324819788921963092936705531441724785356760611729734568481849646771440706593613639719 : Int) * 1099511627776 < ((1719446291868 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 35205511985936054673816808959516156781238889491047265379335907697142970557993114799391651846316577116809038372379850096876672182516603572198816339347788250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS000G015082F01AtanPositive.lo) = N3.frac (1719446291868) 1099511627776 := root129_rdn_cert (1719446291868 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1719446291870 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (62550495471311988185172680765982846538655530166194327599755958318947692460367207821933388745578920635174747144802950664572005959374121201126819911884562908392835182006233 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4792828059445889856694615809658909978445365806833979921774742154490958428092734028874654835233265607677351632174780587046533863573547704172877479595783023354471207927807 rfl
  have hInt17 : (62550495471311988185172680765982846538655530166194327599755958318947692460367207821933388745578920635174747144802950664572005959374121201126819911884562908392835182006233 : Int) * 1099511627776 ≤ (1719446291870 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 35205511766042855405551513176234971263850272475503762439953464137797004587057158908602803202098644320399278870897578190788261959210037237799557287457016976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS000G015082F01AtanPositive.hi) = N3.frac (1719446291870) 1099511627776 := root129_rup_cert (1719446291870 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G015082F01AtanValue.lo = N3.frac (429861572967) (274877906944) := rfl
  have hBridge20 : q11EdgeS000G015082F01AtanValue.hi = N3.frac (859723145935) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1719446291868 : Int) * 274877906944 = (429861572967 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G015082F01AtanPositive.lo) = q11EdgeS000G015082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1719446291870 : Int) * 549755813888 = (859723145935 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G015082F01AtanPositive.hi) = q11EdgeS000G015082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G015082F01 : EV := ⟨⟨((1603854007131 : Rat) / 1099511627776), ((50120437723 : Rat) / 34359738368)⟩, ⟨((749068695921 : Rat) / 549755813888), ((1498137391843 : Rat) / 1099511627776)⟩, ⟨((429861572967 : Rat) / 274877906944), ((859723145935 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G015082F01AtU_exact : edge q11EdgeS000G015082F01U q11EdgeS000G015082Y = q11EdgeS000G015082F01 := by
  refine q11Edge082_exact q11EdgeS000G015082F01U q11EdgeS000G015082Y q11EdgeS000G015082F01LogArgument q11EdgeS000G015082F01AtanArgument q11EdgeS000G015082F01LogValue q11EdgeS000G015082F01AtanValue q11EdgeS000G015082F01
    q11EdgeS000G015082F01LogArgument_exact q11EdgeS000G015082F01AtanArgument_exact q11EdgeS000G015082F01LogValue_exact q11EdgeS000G015082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082F01U = N3.frac (19532953945535965200829) (5000706731023829605000) := rfl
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
  have hInt18 : (0 : Int) * 5000706731023829605000 ≤ (19532953945535965200829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19532953945535965200829 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G015082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000141346204765921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000141346204765920 rfl
  have hInt22 : (0 : Int) * 1000141346204765921 ≤ (27225606190000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27225606190000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G015082F01LogValue.lo = N3.frac (749068695921) (274877906944) := rfl
  have hBridge25 : q11EdgeS000G015082F01LogValue.hi = N3.frac (1498137391843) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (749068695921 : Int) * (549755813888 : Int) = (749068695921 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082F01LogValue.lo) = N3.frac (749068695921) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1498137391843 : Int) * (1099511627776 : Int) = (1498137391843 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082F01LogValue.hi) = N3.frac (1498137391843) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G015082F01AtanValue.lo = N3.frac (429861572967) (274877906944) := rfl
  have hBridge37 : q11EdgeS000G015082F01AtanValue.hi = N3.frac (859723145935) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((749068695921 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (199312882033 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082F01LogValue.lo) - (1 : Rat)) = N3.frac (199312882033) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2749167598929205344019404554240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19532953945535965200829 : Int) * (199312882033 : Int) * (2749167598929205344019404554240000 : Int) = (3893169345502631739031623630805357 : Int) * 5000706731023829605000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS000G015082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082F01LogValue.lo) - (1 : Rat))) = N3.frac (3893169345502631739031623630805357) (2749167598929205344019404554240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000141346204765921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2147787186663441675015159808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (27225606190000000 : Int) * (429861572967 : Int) * (2147787186663441675015159808 : Int) = (91431577357917905201015625 : Int) * 1000141346204765921 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS000G015082Y * q11EdgeS000G015082F01AtanValue.lo) = N3.frac (91431577357917905201015625) (2147787186663441675015159808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2749167598929205344019404554240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2147787186663441675015159808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2749167598929205344019404554240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((3893169345502631739031623630805357 : Int) * 2147787186663441675015159808 + (91431577357917905201015625 : Int) * 2749167598929205344019404554240000) * (2749167598929205344019404554240000 : Int) = (4010201764520766657688923630805357 : Int) * 2749167598929205344019404554240000 * 2147787186663441675015159808 := rfl
  have hBridge57 : ((q11EdgeS000G015082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082F01AtanValue.lo)) = N3.frac (4010201764520766657688923630805357) (2749167598929205344019404554240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1498137391843 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (398625764067 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082F01LogValue.hi) - (1 : Rat)) = N3.frac (398625764067) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5498335197858410688038809108480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (19532953945535965200829 : Int) * (398625764067 : Int) * (5498335197858410688038809108480000 : Int) = (7786338691024796432008783226811543 : Int) * 5000706731023829605000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G015082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082F01LogValue.hi) - (1 : Rat))) = N3.frac (7786338691024796432008783226811543) (5498335197858410688038809108480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000141346204765921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4295574373326883350030319616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (27225606190000000 : Int) * (859723145935 : Int) * (4295574373326883350030319616 : Int) = (182863154716048510450390625 : Int) * 1000141346204765921 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G015082Y * q11EdgeS000G015082F01AtanValue.hi) = N3.frac (182863154716048510450390625) (4295574373326883350030319616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5498335197858410688038809108480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4295574373326883350030319616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5498335197858410688038809108480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((7786338691024796432008783226811543 : Int) * 4295574373326883350030319616 + (182863154716048510450390625 : Int) * 5498335197858410688038809108480000) * (5498335197858410688038809108480000 : Int) = (8020403529061338525385283226811543 : Int) * 5498335197858410688038809108480000 * 4295574373326883350030319616 := rfl
  have hBridge77 : ((q11EdgeS000G015082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082F01AtanValue.hi)) = N3.frac (8020403529061338525385283226811543) (5498335197858410688038809108480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2749167598929205344019404554240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1603854007131 : Int) * 2749167598929205344019404554240000 ≤ (4010201764520766657688923630805357 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1099736559954027413735296605356032 rfl
  have hInt80 : (4010201764520766657688923630805357 : Int) * 1099511627776 < ((1603854007131 : Int)+1) * 2749167598929205344019404554240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1649431038975177930284107948883967 rfl
  have hBridge81 : (rdn ((q11EdgeS000G015082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082F01AtanValue.lo))) = N3.frac (1603854007131) 1099511627776 := root129_rdn_cert (1603854007131 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5498335197858410688038809108480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1603854007136 : Int)-1) * 5498335197858410688038809108480000 < (8020403529061338525385283226811543 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1982191022195855237364541311418367 rfl
  have hInt84 : (8020403529061338525385283226811543 : Int) * 1099511627776 ≤ (1603854007136 : Int) * 5498335197858410688038809108480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3516144175662555450674267797061632 rfl
  have hBridge85 : (rup ((q11EdgeS000G015082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082F01AtanValue.hi))) = N3.frac (1603854007136) 1099511627776 := root129_rup_cert (1603854007136 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G015082F01.g.lo = N3.frac (1603854007131) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1603854007131 : Int) * 1099511627776 = (1603854007131 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G015082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082F01AtanValue.lo))) = q11EdgeS000G015082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G015082F01.g.hi = N3.frac (50120437723) (34359738368) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1603854007136 : Int) * 34359738368 = (50120437723 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G015082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082F01AtanValue.hi))) = q11EdgeS000G015082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G015082F01.l.lo = N3.frac (749068695921) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (749068695921 : Int) * 549755813888 = (749068695921 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082F01LogValue.lo) = q11EdgeS000G015082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G015082F01.l.hi = N3.frac (1498137391843) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1498137391843 : Int) * 1099511627776 = (1498137391843 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082F01LogValue.hi) = q11EdgeS000G015082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G015082F01.a.lo = N3.frac (429861572967) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (429861572967 : Int) * 274877906944 = (429861572967 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS000G015082F01AtanValue.lo = q11EdgeS000G015082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G015082F01.a.hi = N3.frac (859723145935) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (859723145935 : Int) * 549755813888 = (859723145935 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G015082F01AtanValue.hi = q11EdgeS000G015082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G015082F01_exact : edge (q11EdgeS000G015082X + frequencyEdge 1) q11EdgeS000G015082Y = q11EdgeS000G015082F01 := by
  rw [q11EdgeS000G015082F01U_exact]
  exact q11EdgeS000G015082F01AtU_exact

end Li2Lean.P0.Q11Data
end
