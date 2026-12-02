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
def q11EdgeS000G015082F04U : Rat := ((34535074138607454015829 : Rat) / 5000706731023829605000)
def q11EdgeS000G015082F04LogArgument : Rat := ((1192689876599923706146432181442150778982557241 : Rat) / 25007067809707036093241710360074456025000000)
def q11EdgeS000G015082F04AtanArgument : Rat := ((34535074138607454015829 : Rat) / 136128030950000000000)
theorem q11EdgeS000G015082F04U_exact : q11EdgeS000G015082X + frequencyEdge 4 = q11EdgeS000G015082F04U := by
  have hBridge1 : q11EdgeS000G015082X = N3.frac (12031893849000220793329) (5000706731023829605000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031893849000220793329 : Int) * 2 + (9 : Int) * 5000706731023829605000) * (5000706731023829605000 : Int) = (34535074138607454015829 : Int) * 5000706731023829605000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G015082X + frequencyEdge 4) = N3.frac (34535074138607454015829) (5000706731023829605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G015082F04U = N3.frac (34535074138607454015829) (5000706731023829605000) := rfl
  have hInt9 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34535074138607454015829 : Int) * 5000706731023829605000 = (34535074138607454015829 : Int) * 5000706731023829605000 := rfl
  have hBridge12 : (q11EdgeS000G015082X + frequencyEdge 4) = q11EdgeS000G015082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G015082F04LogArgument_exact : q11EdgeS000G015082F04U ^ 2 + q11EdgeS000G015082Y ^ 2 = q11EdgeS000G015082F04LogArgument := by
  have hBridge1 : q11EdgeS000G015082F04U = N3.frac (34535074138607454015829) (5000706731023829605000) := rfl
  have hInt2 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34535074138607454015829 : Int) * (34535074138607454015829 : Int) * (25007067809707036093241710360074456025000000 : Int) = (1192671345759113381988529681442150778982557241 : Int) * 5000706731023829605000 * 5000706731023829605000 := rfl
  have hBridge6 : (q11EdgeS000G015082F04U * q11EdgeS000G015082F04U) = N3.frac (1192671345759113381988529681442150778982557241) (25007067809707036093241710360074456025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082F04U ^ 2) = (q11EdgeS000G015082F04U * q11EdgeS000G015082F04U) := pow_two q11EdgeS000G015082F04U
  have hBridge8 : (q11EdgeS000G015082F04U ^ 2) = N3.frac (1192671345759113381988529681442150778982557241) (25007067809707036093241710360074456025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1192671345759113381988529681442150778982557241 : Int) * 1000282712388281443729668414402978241 + (741233632412966316100000000000000 : Int) * 25007067809707036093241710360074456025000000) * (25007067809707036093241710360074456025000000 : Int) = (1192689876599923706146432181442150778982557241 : Int) * 25007067809707036093241710360074456025000000 * 1000282712388281443729668414402978241 := rfl
  have hBridge21 : ((q11EdgeS000G015082F04U ^ 2) + (q11EdgeS000G015082Y ^ 2)) = N3.frac (1192689876599923706146432181442150778982557241) (25007067809707036093241710360074456025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G015082F04LogArgument = N3.frac (1192689876599923706146432181442150778982557241) (25007067809707036093241710360074456025000000) := rfl
  have hInt23 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1192689876599923706146432181442150778982557241 : Int) * 25007067809707036093241710360074456025000000 = (1192689876599923706146432181442150778982557241 : Int) * 25007067809707036093241710360074456025000000 := rfl
  have hBridge26 : ((q11EdgeS000G015082F04U ^ 2) + (q11EdgeS000G015082Y ^ 2)) = q11EdgeS000G015082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G015082F04AtanArgument_exact : q11EdgeS000G015082F04U / q11EdgeS000G015082Y = q11EdgeS000G015082F04AtanArgument := by
  have hBridge1 : q11EdgeS000G015082F04U = N3.frac (34535074138607454015829) (5000706731023829605000) := rfl
  have hBridge2 : q11EdgeS000G015082Y = N3.frac (27225606190000000) (1000141346204765921) := rfl
  have hInt3 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000141346204765921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (136128030950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (27225606190000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34535074138607454015829 : Int) * 1000141346204765921 * (136128030950000000000 : Int) = (34535074138607454015829 : Int) * 5000706731023829605000 * (27225606190000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G015082F04U / q11EdgeS000G015082Y) = N3.frac (34535074138607454015829) (136128030950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G015082F04AtanArgument = N3.frac (34535074138607454015829) (136128030950000000000) := rfl
  have hInt10 : (136128030950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (136128030950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (34535074138607454015829 : Int) * 136128030950000000000 = (34535074138607454015829 : Int) * 136128030950000000000 := rfl
  have hBridge13 : (q11EdgeS000G015082F04U / q11EdgeS000G015082Y) = q11EdgeS000G015082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G015082F04LogK : Int := 6
def q11EdgeS000G015082F04LogDown : Rat := ((819378593803 : Rat) / 1099511627776)
def q11EdgeS000G015082F04LogUp : Rat := ((204844648451 : Rat) / 274877906944)
def q11EdgeS000G015082F04LogY : Rat := ((-280133033973 : Rat) / 1918890221579)
theorem q11EdgeS000G015082F04LogK_exact : logRed q11EdgeS000G015082F04LogArgument = q11EdgeS000G015082F04LogK := by
  have hBridge1 : q11EdgeS000G015082F04LogArgument = N3.frac (1192689876599923706146432181442150778982557241) (25007067809707036093241710360074456025000000) := rfl
  have hInt2 : (25007067809707036093241710360074456025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2475174894389757134432753395786074238796361 : Int) * 1192689876599923706146432181442150778982557241 + (-118051267018479500365025911732108436378559425 : Int) * 25007067809707036093241710360074456025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G015082F04LogArgument.num = (1192689876599923706146432181442150778982557241 : Int) ∧ q11EdgeS000G015082F04LogArgument.den = (25007067809707036093241710360074456025000000 : Nat) := N3.canonical hInt2 (2475174894389757134432753395786074238796361) (-118051267018479500365025911732108436378559425) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1192689876599923706146432181442150778982557241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1192689876599923706146432181442150778982557241 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1192689876599923706146432181442150778982557241 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25007067809707036093241710360074456025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25007067809707036093241710360074456025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25007067809707036093241710360074456025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (800226169910625154983734731522382592800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1192689876599923706146432181442150778982557241 : Int) * 1 * (800226169910625154983734731522382592800000000 : Int) = (1192689876599923706146432181442150778982557241 : Int) * 25007067809707036093241710360074456025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS000G015082F04LogArgument / pow2z (5 : Int)) = N3.frac (1192689876599923706146432181442150778982557241) (800226169910625154983734731522382592800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (800226169910625154983734731522382592800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 800226169910625154983734731522382592799999999 rfl
  have hInt41 : (4 : Int) * 800226169910625154983734731522382592800000000 < (1192689876599923706146432181442150778982557241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 377164950157270498504357618236921965747671722 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G015082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS000G015082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G015082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1192689876599923706146432181442150778982557241 : Int) - (Nat.log2 25007067809707036093241710360074456025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G015082F04LogArgument (5) he hBridge42
theorem q11EdgeS000G015082F04LogDown_exact : rdn (q11EdgeS000G015082F04LogArgument / pow2z q11EdgeS000G015082F04LogK) = q11EdgeS000G015082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G015082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G015082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G015082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082F04LogArgument = N3.frac (1192689876599923706146432181442150778982557241) (25007067809707036093241710360074456025000000) := rfl
  have hInt10 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1600452339821250309967469463044765185600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1192689876599923706146432181442150778982557241 : Int) * 1 * (1600452339821250309967469463044765185600000000 : Int) = (1192689876599923706146432181442150778982557241 : Int) * 25007067809707036093241710360074456025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082F04LogArgument / pow2z q11EdgeS000G015082F04LogK) = N3.frac (1192689876599923706146432181442150778982557241) (1600452339821250309967469463044765185600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1600452339821250309967469463044765185600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (819378593803 : Int) * 1600452339821250309967469463044765185600000000 ≤ (1192689876599923706146432181442150778982557241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 881507104051340728286609560279616326205526016 rfl
  have hInt18 : (1192689876599923706146432181442150778982557241 : Int) * 1099511627776 < ((819378593803 : Int)+1) * 1600452339821250309967469463044765185600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 718945235769909581680859902765148859394473983 rfl
  have hBridge19 : (rdn (q11EdgeS000G015082F04LogArgument / pow2z q11EdgeS000G015082F04LogK)) = N3.frac (819378593803) 1099511627776 := root129_rdn_cert (819378593803 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G015082F04LogDown = N3.frac (819378593803) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819378593803 : Int) * 1099511627776 = (819378593803 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G015082F04LogArgument / pow2z q11EdgeS000G015082F04LogK)) = q11EdgeS000G015082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G015082F04LogUp_exact : rup (q11EdgeS000G015082F04LogArgument / pow2z q11EdgeS000G015082F04LogK) = q11EdgeS000G015082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G015082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G015082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G015082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082F04LogArgument = N3.frac (1192689876599923706146432181442150778982557241) (25007067809707036093241710360074456025000000) := rfl
  have hInt10 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1600452339821250309967469463044765185600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1192689876599923706146432181442150778982557241 : Int) * 1 * (1600452339821250309967469463044765185600000000 : Int) = (1192689876599923706146432181442150778982557241 : Int) * 25007067809707036093241710360074456025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082F04LogArgument / pow2z q11EdgeS000G015082F04LogK) = N3.frac (1192689876599923706146432181442150778982557241) (1600452339821250309967469463044765185600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1600452339821250309967469463044765185600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((819378593804 : Int)-1) * 1600452339821250309967469463044765185600000000 < (1192689876599923706146432181442150778982557241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 881507104051340728286609560279616326205526015 rfl
  have hInt18 : (1192689876599923706146432181442150778982557241 : Int) * 1099511627776 ≤ (819378593804 : Int) * 1600452339821250309967469463044765185600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 718945235769909581680859902765148859394473984 rfl
  have hBridge19 : (rup (q11EdgeS000G015082F04LogArgument / pow2z q11EdgeS000G015082F04LogK)) = N3.frac (819378593804) 1099511627776 := root129_rup_cert (819378593804 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G015082F04LogUp = N3.frac (204844648451) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819378593804 : Int) * 274877906944 = (204844648451 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G015082F04LogArgument / pow2z q11EdgeS000G015082F04LogK)) = q11EdgeS000G015082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G015082F04LogY_exact : logCoordinate q11EdgeS000G015082F04LogDown = q11EdgeS000G015082F04LogY := by
  have hBridge1 : q11EdgeS000G015082F04LogDown = N3.frac (819378593803) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((819378593803 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-280133033973 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G015082F04LogDown - (1 : Rat)) = N3.frac (-280133033973) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((819378593803 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1918890221579 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G015082F04LogDown + (1 : Rat)) = N3.frac (1918890221579) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1918890221579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1918890221579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-280133033973 : Int) * 1099511627776 * (1918890221579 : Int) = (-280133033973 : Int) * 1099511627776 * (1918890221579 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G015082F04LogDown - (1 : Rat)) / (q11EdgeS000G015082F04LogDown + (1 : Rat))) = N3.frac (-280133033973) (1918890221579) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G015082F04LogDown = ((q11EdgeS000G015082F04LogDown - (1 : Rat)) / (q11EdgeS000G015082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G015082F04LogDown = N3.frac (-280133033973) (1918890221579) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G015082F04LogY = N3.frac (-280133033973) (1918890221579) := rfl
  have hInt23 : (1918890221579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1918890221579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-280133033973 : Int) * 1918890221579 = (-280133033973 : Int) * 1918890221579 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G015082F04LogDown = q11EdgeS000G015082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G015082F04LogH0 : Rat := ((262467875465385897656948466188138529350128174643261225243420568532295140666935145707023449269384506682105204230924853324493612 : Rat) / 260592568823236016016024212785190674479799139531765288483365748995569819804572264580814538049332548181409869772109067302647385)
def q11EdgeS000G015082F04LogH1 : Rat := ((71691042664384215347834102649511251794521937550520368673211337722503720598413432323389587479784908289 : Rat) / 212316146014582451673900165489560140179332972951827747273248484222044885990607582079271060943986017955)
def q11EdgeS000G015082F04LogH2 : Rat := ((3903577157841632762784457055670425661283969899691964095873539191071978263392 : Rat) / 19220359566594250920844608454528997151158410033738530908383350613631658460585)
def q11EdgeS000G015082F04LogH3 : Rat := ((151654949932057266201944183191824380746067257385095 : Rat) / 1043977753374813658881452989462780814068644825314237)
def q11EdgeS000G015082F04LogH4 : Rat := ((41209807157692802639268212 : Rat) / 364531828564678868008070859)
def q11EdgeS000G015082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G015082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G015082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G015082F04LogP1 : Rat := ((78474516722917972164729 : Rat) / 3682139682471503717253241)
def q11EdgeS000G015082F04LogP2 : Rat := ((6158249774895532469267555571091893246311643441 : Rat) / 13558152641231346219239649213802348234657725004081)
def q11EdgeS000G015082F04LogP3 : Rat := ((483265674943945300439433469656359681009003457131555794926492364392489 : Rat) / 49923011861283768625570411570205187405606259827892288073722988606835476521)
def q11EdgeS000G015082F04LogP4 : Rat := ((37924040290000876329755150485930630398082451461343756197317126836328011992873320606318320481 : Rat) / 183823503042928529587792351073212242579509067490759954349132886772333234623902668466901351466654561)
def q11EdgeS000G015082F04LogP5 : Rat := ((2976070733938288712294306460351522032832429750982629291275250798794076746395804627194793214878842054728795146514649 : Rat) / 676863815125288353288374578662832920726751011770818931125625322066415116375512375534583215712552073198467194213270304682201)
def q11EdgeS000G015082F04LogP6 : Rat := ((233545712579027000563023354004970736141210557808145762399529024140097698118340308501034694014611589178031525792516537340116619062039615121 : Rat) / 2492307113301879852241343174052868530546866057922765390995704956576330629731743461459437505236460871962479211587279120205533571313225060469142263441)
theorem q11EdgeS000G015082F04LogH6_exact : hsum (q11EdgeS000G015082F04LogY ^ 2) 6 0 = q11EdgeS000G015082F04LogH6 := by
  have hBridge1 : q11EdgeS000G015082F04LogY = N3.frac (-280133033973) (1918890221579) := rfl
  have hInt2 : (1918890221579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918890221579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3682139682471503717253241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280133033973 : Int) * (-280133033973 : Int) * (3682139682471503717253241 : Int) = (78474516722917972164729 : Int) * 1918890221579 * 1918890221579 := rfl
  have hBridge6 : (q11EdgeS000G015082F04LogY * q11EdgeS000G015082F04LogY) = N3.frac (78474516722917972164729) (3682139682471503717253241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082F04LogY ^ 2) = (q11EdgeS000G015082F04LogY * q11EdgeS000G015082F04LogY) := pow_two q11EdgeS000G015082F04LogY
  have hBridge8 : (q11EdgeS000G015082F04LogY ^ 2) = N3.frac (78474516722917972164729) (3682139682471503717253241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G015082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G015082F04LogH5_exact : hsum (q11EdgeS000G015082F04LogY ^ 2) 5 1 = q11EdgeS000G015082F04LogH5 := by
  have hBridge1 : q11EdgeS000G015082F04LogY = N3.frac (-280133033973) (1918890221579) := rfl
  have hInt2 : (1918890221579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918890221579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3682139682471503717253241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280133033973 : Int) * (-280133033973 : Int) * (3682139682471503717253241 : Int) = (78474516722917972164729 : Int) * 1918890221579 * 1918890221579 := rfl
  have hBridge6 : (q11EdgeS000G015082F04LogY * q11EdgeS000G015082F04LogY) = N3.frac (78474516722917972164729) (3682139682471503717253241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082F04LogY ^ 2) = (q11EdgeS000G015082F04LogY * q11EdgeS000G015082F04LogY) := pow_two q11EdgeS000G015082F04LogY
  have hBridge8 : (q11EdgeS000G015082F04LogY ^ 2) = N3.frac (78474516722917972164729) (3682139682471503717253241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3682139682471503717253241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78474516722917972164729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3682139682471503717253241 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G015082F04LogY ^ 2) * q11EdgeS000G015082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G015082F04LogY ^ 2) * q11EdgeS000G015082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G015082F04LogY ^ 2) * q11EdgeS000G015082F04LogH6)) = q11EdgeS000G015082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082F04LogY ^ 2) 5 0 q11EdgeS000G015082F04LogH6 q11EdgeS000G015082F04LogH5 q11EdgeS000G015082F04LogH6_exact hBridge32
theorem q11EdgeS000G015082F04LogH4_exact : hsum (q11EdgeS000G015082F04LogY ^ 2) 4 2 = q11EdgeS000G015082F04LogH4 := by
  have hBridge1 : q11EdgeS000G015082F04LogY = N3.frac (-280133033973) (1918890221579) := rfl
  have hInt2 : (1918890221579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918890221579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3682139682471503717253241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280133033973 : Int) * (-280133033973 : Int) * (3682139682471503717253241 : Int) = (78474516722917972164729 : Int) * 1918890221579 * 1918890221579 := rfl
  have hBridge6 : (q11EdgeS000G015082F04LogY * q11EdgeS000G015082F04LogY) = N3.frac (78474516722917972164729) (3682139682471503717253241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082F04LogY ^ 2) = (q11EdgeS000G015082F04LogY * q11EdgeS000G015082F04LogY) := pow_two q11EdgeS000G015082F04LogY
  have hBridge8 : (q11EdgeS000G015082F04LogY ^ 2) = N3.frac (78474516722917972164729) (3682139682471503717253241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082F04LogH4 = N3.frac (41209807157692802639268212) (364531828564678868008070859) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3682139682471503717253241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40503536507186540889785651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78474516722917972164729 : Int) * (1 : Int) * (40503536507186540889785651 : Int) = (78474516722917972164729 : Int) * 3682139682471503717253241 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G015082F04LogY ^ 2) * q11EdgeS000G015082F04LogH5) = N3.frac (78474516722917972164729) (40503536507186540889785651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40503536507186540889785651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (364531828564678868008070859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40503536507186540889785651 + (78474516722917972164729 : Int) * 9) * (364531828564678868008070859 : Int) = (41209807157692802639268212 : Int) * 9 * 40503536507186540889785651 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G015082F04LogY ^ 2) * q11EdgeS000G015082F04LogH5)) = N3.frac (41209807157692802639268212) (364531828564678868008070859) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (364531828564678868008070859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (364531828564678868008070859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41209807157692802639268212 : Int) * 364531828564678868008070859 = (41209807157692802639268212 : Int) * 364531828564678868008070859 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G015082F04LogY ^ 2) * q11EdgeS000G015082F04LogH5)) = q11EdgeS000G015082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082F04LogY ^ 2) 4 1 q11EdgeS000G015082F04LogH5 q11EdgeS000G015082F04LogH4 q11EdgeS000G015082F04LogH5_exact hBridge32
theorem q11EdgeS000G015082F04LogH3_exact : hsum (q11EdgeS000G015082F04LogY ^ 2) 3 3 = q11EdgeS000G015082F04LogH3 := by
  have hBridge1 : q11EdgeS000G015082F04LogY = N3.frac (-280133033973) (1918890221579) := rfl
  have hInt2 : (1918890221579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918890221579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3682139682471503717253241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280133033973 : Int) * (-280133033973 : Int) * (3682139682471503717253241 : Int) = (78474516722917972164729 : Int) * 1918890221579 * 1918890221579 := rfl
  have hBridge6 : (q11EdgeS000G015082F04LogY * q11EdgeS000G015082F04LogY) = N3.frac (78474516722917972164729) (3682139682471503717253241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082F04LogY ^ 2) = (q11EdgeS000G015082F04LogY * q11EdgeS000G015082F04LogY) := pow_two q11EdgeS000G015082F04LogY
  have hBridge8 : (q11EdgeS000G015082F04LogY ^ 2) = N3.frac (78474516722917972164729) (3682139682471503717253241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082F04LogH3 = N3.frac (151654949932057266201944183191824380746067257385095) (1043977753374813658881452989462780814068644825314237) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082F04LogH4 = N3.frac (41209807157692802639268212) (364531828564678868008070859) := rfl
  have hInt19 : (3682139682471503717253241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (364531828564678868008070859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (149139679053544808411636141351825830581234975044891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78474516722917972164729 : Int) * (41209807157692802639268212 : Int) * (149139679053544808411636141351825830581234975044891 : Int) = (359324411216065398615434548571221452118897477172 : Int) * 3682139682471503717253241 * 364531828564678868008070859 := rfl
  have hBridge23 : ((q11EdgeS000G015082F04LogY ^ 2) * q11EdgeS000G015082F04LogH4) = N3.frac (359324411216065398615434548571221452118897477172) (149139679053544808411636141351825830581234975044891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (149139679053544808411636141351825830581234975044891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1043977753374813658881452989462780814068644825314237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 149139679053544808411636141351825830581234975044891 + (359324411216065398615434548571221452118897477172 : Int) * 7) * (1043977753374813658881452989462780814068644825314237 : Int) = (151654949932057266201944183191824380746067257385095 : Int) * 7 * 149139679053544808411636141351825830581234975044891 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G015082F04LogY ^ 2) * q11EdgeS000G015082F04LogH4)) = N3.frac (151654949932057266201944183191824380746067257385095) (1043977753374813658881452989462780814068644825314237) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1043977753374813658881452989462780814068644825314237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1043977753374813658881452989462780814068644825314237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (151654949932057266201944183191824380746067257385095 : Int) * 1043977753374813658881452989462780814068644825314237 = (151654949932057266201944183191824380746067257385095 : Int) * 1043977753374813658881452989462780814068644825314237 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G015082F04LogY ^ 2) * q11EdgeS000G015082F04LogH4)) = q11EdgeS000G015082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082F04LogY ^ 2) 3 2 q11EdgeS000G015082F04LogH4 q11EdgeS000G015082F04LogH3 q11EdgeS000G015082F04LogH4_exact hBridge32
theorem q11EdgeS000G015082F04LogH2_exact : hsum (q11EdgeS000G015082F04LogY ^ 2) 2 4 = q11EdgeS000G015082F04LogH2 := by
  have hBridge1 : q11EdgeS000G015082F04LogY = N3.frac (-280133033973) (1918890221579) := rfl
  have hInt2 : (1918890221579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918890221579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3682139682471503717253241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280133033973 : Int) * (-280133033973 : Int) * (3682139682471503717253241 : Int) = (78474516722917972164729 : Int) * 1918890221579 * 1918890221579 := rfl
  have hBridge6 : (q11EdgeS000G015082F04LogY * q11EdgeS000G015082F04LogY) = N3.frac (78474516722917972164729) (3682139682471503717253241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082F04LogY ^ 2) = (q11EdgeS000G015082F04LogY * q11EdgeS000G015082F04LogY) := pow_two q11EdgeS000G015082F04LogY
  have hBridge8 : (q11EdgeS000G015082F04LogY ^ 2) = N3.frac (78474516722917972164729) (3682139682471503717253241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082F04LogH2 = N3.frac (3903577157841632762784457055670425661283969899691964095873539191071978263392) (19220359566594250920844608454528997151158410033738530908383350613631658460585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082F04LogH3 = N3.frac (151654949932057266201944183191824380746067257385095) (1043977753374813658881452989462780814068644825314237) := rfl
  have hInt19 : (3682139682471503717253241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1043977753374813658881452989462780814068644825314237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3844071913318850184168921690905799430231682006747706181676670122726331692117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78474516722917972164729 : Int) * (151654949932057266201944183191824380746067257385095 : Int) * (3844071913318850184168921690905799430231682006747706181676670122726331692117 : Int) = (11901048904556515723107072952925246210457578588851582839373813669129314255 : Int) * 3682139682471503717253241 * 1043977753374813658881452989462780814068644825314237 := rfl
  have hBridge23 : ((q11EdgeS000G015082F04LogY ^ 2) * q11EdgeS000G015082F04LogH3) = N3.frac (11901048904556515723107072952925246210457578588851582839373813669129314255) (3844071913318850184168921690905799430231682006747706181676670122726331692117) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3844071913318850184168921690905799430231682006747706181676670122726331692117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19220359566594250920844608454528997151158410033738530908383350613631658460585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3844071913318850184168921690905799430231682006747706181676670122726331692117 + (11901048904556515723107072952925246210457578588851582839373813669129314255 : Int) * 5) * (19220359566594250920844608454528997151158410033738530908383350613631658460585 : Int) = (3903577157841632762784457055670425661283969899691964095873539191071978263392 : Int) * 5 * 3844071913318850184168921690905799430231682006747706181676670122726331692117 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G015082F04LogY ^ 2) * q11EdgeS000G015082F04LogH3)) = N3.frac (3903577157841632762784457055670425661283969899691964095873539191071978263392) (19220359566594250920844608454528997151158410033738530908383350613631658460585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19220359566594250920844608454528997151158410033738530908383350613631658460585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19220359566594250920844608454528997151158410033738530908383350613631658460585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3903577157841632762784457055670425661283969899691964095873539191071978263392 : Int) * 19220359566594250920844608454528997151158410033738530908383350613631658460585 = (3903577157841632762784457055670425661283969899691964095873539191071978263392 : Int) * 19220359566594250920844608454528997151158410033738530908383350613631658460585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G015082F04LogY ^ 2) * q11EdgeS000G015082F04LogH3)) = q11EdgeS000G015082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082F04LogY ^ 2) 2 3 q11EdgeS000G015082F04LogH3 q11EdgeS000G015082F04LogH2 q11EdgeS000G015082F04LogH3_exact hBridge32
theorem q11EdgeS000G015082F04LogH1_exact : hsum (q11EdgeS000G015082F04LogY ^ 2) 1 5 = q11EdgeS000G015082F04LogH1 := by
  have hBridge1 : q11EdgeS000G015082F04LogY = N3.frac (-280133033973) (1918890221579) := rfl
  have hInt2 : (1918890221579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918890221579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3682139682471503717253241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280133033973 : Int) * (-280133033973 : Int) * (3682139682471503717253241 : Int) = (78474516722917972164729 : Int) * 1918890221579 * 1918890221579 := rfl
  have hBridge6 : (q11EdgeS000G015082F04LogY * q11EdgeS000G015082F04LogY) = N3.frac (78474516722917972164729) (3682139682471503717253241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082F04LogY ^ 2) = (q11EdgeS000G015082F04LogY * q11EdgeS000G015082F04LogY) := pow_two q11EdgeS000G015082F04LogY
  have hBridge8 : (q11EdgeS000G015082F04LogY ^ 2) = N3.frac (78474516722917972164729) (3682139682471503717253241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082F04LogH1 = N3.frac (71691042664384215347834102649511251794521937550520368673211337722503720598413432323389587479784908289) (212316146014582451673900165489560140179332972951827747273248484222044885990607582079271060943986017955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082F04LogH2 = N3.frac (3903577157841632762784457055670425661283969899691964095873539191071978263392) (19220359566594250920844608454528997151158410033738530908383350613631658460585) := rfl
  have hInt19 : (3682139682471503717253241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19220359566594250920844608454528997151158410033738530908383350613631658460585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (70772048671527483891300055163186713393110990983942582424416161407348295330202527359757020314662005985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78474516722917972164729 : Int) * (3903577157841632762784457055670425661283969899691964095873539191071978263392 : Int) * (70772048671527483891300055163186713393110990983942582424416161407348295330202527359757020314662005985 : Int) = (306331330952243818844682495441512800470315522192595416265058771718475089403634987877522388374300768 : Int) * 3682139682471503717253241 * 19220359566594250920844608454528997151158410033738530908383350613631658460585 := rfl
  have hBridge23 : ((q11EdgeS000G015082F04LogY ^ 2) * q11EdgeS000G015082F04LogH2) = N3.frac (306331330952243818844682495441512800470315522192595416265058771718475089403634987877522388374300768) (70772048671527483891300055163186713393110990983942582424416161407348295330202527359757020314662005985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (70772048671527483891300055163186713393110990983942582424416161407348295330202527359757020314662005985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (212316146014582451673900165489560140179332972951827747273248484222044885990607582079271060943986017955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 70772048671527483891300055163186713393110990983942582424416161407348295330202527359757020314662005985 + (306331330952243818844682495441512800470315522192595416265058771718475089403634987877522388374300768 : Int) * 3) * (212316146014582451673900165489560140179332972951827747273248484222044885990607582079271060943986017955 : Int) = (71691042664384215347834102649511251794521937550520368673211337722503720598413432323389587479784908289 : Int) * 3 * 70772048671527483891300055163186713393110990983942582424416161407348295330202527359757020314662005985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G015082F04LogY ^ 2) * q11EdgeS000G015082F04LogH2)) = N3.frac (71691042664384215347834102649511251794521937550520368673211337722503720598413432323389587479784908289) (212316146014582451673900165489560140179332972951827747273248484222044885990607582079271060943986017955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (212316146014582451673900165489560140179332972951827747273248484222044885990607582079271060943986017955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (212316146014582451673900165489560140179332972951827747273248484222044885990607582079271060943986017955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (71691042664384215347834102649511251794521937550520368673211337722503720598413432323389587479784908289 : Int) * 212316146014582451673900165489560140179332972951827747273248484222044885990607582079271060943986017955 = (71691042664384215347834102649511251794521937550520368673211337722503720598413432323389587479784908289 : Int) * 212316146014582451673900165489560140179332972951827747273248484222044885990607582079271060943986017955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G015082F04LogY ^ 2) * q11EdgeS000G015082F04LogH2)) = q11EdgeS000G015082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082F04LogY ^ 2) 1 4 q11EdgeS000G015082F04LogH2 q11EdgeS000G015082F04LogH1 q11EdgeS000G015082F04LogH2_exact hBridge32
theorem q11EdgeS000G015082F04LogH0_exact : hsum (q11EdgeS000G015082F04LogY ^ 2) 0 6 = q11EdgeS000G015082F04LogH0 := by
  have hBridge1 : q11EdgeS000G015082F04LogY = N3.frac (-280133033973) (1918890221579) := rfl
  have hInt2 : (1918890221579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918890221579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3682139682471503717253241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280133033973 : Int) * (-280133033973 : Int) * (3682139682471503717253241 : Int) = (78474516722917972164729 : Int) * 1918890221579 * 1918890221579 := rfl
  have hBridge6 : (q11EdgeS000G015082F04LogY * q11EdgeS000G015082F04LogY) = N3.frac (78474516722917972164729) (3682139682471503717253241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082F04LogY ^ 2) = (q11EdgeS000G015082F04LogY * q11EdgeS000G015082F04LogY) := pow_two q11EdgeS000G015082F04LogY
  have hBridge8 : (q11EdgeS000G015082F04LogY ^ 2) = N3.frac (78474516722917972164729) (3682139682471503717253241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082F04LogH0 = N3.frac (262467875465385897656948466188138529350128174643261225243420568532295140666935145707023449269384506682105204230924853324493612) (260592568823236016016024212785190674479799139531765288483365748995569819804572264580814538049332548181409869772109067302647385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082F04LogH1 = N3.frac (71691042664384215347834102649511251794521937550520368673211337722503720598413432323389587479784908289) (212316146014582451673900165489560140179332972951827747273248484222044885990607582079271060943986017955) := rfl
  have hInt19 : (3682139682471503717253241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (212316146014582451673900165489560140179332972951827747273248484222044885990607582079271060943986017955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (260592568823236016016024212785190674479799139531765288483365748995569819804572264580814538049332548181409869772109067302647385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78474516722917972164729 : Int) * (71691042664384215347834102649511251794521937550520368673211337722503720598413432323389587479784908289 : Int) * (260592568823236016016024212785190674479799139531765288483365748995569819804572264580814538049332548181409869772109067302647385 : Int) = (1875306642149881640924253402947854870329035111495936760054819536725320862362881126208911220051958500695334458815786021846227 : Int) * 3682139682471503717253241 * 212316146014582451673900165489560140179332972951827747273248484222044885990607582079271060943986017955 := rfl
  have hBridge23 : ((q11EdgeS000G015082F04LogY ^ 2) * q11EdgeS000G015082F04LogH1) = N3.frac (1875306642149881640924253402947854870329035111495936760054819536725320862362881126208911220051958500695334458815786021846227) (260592568823236016016024212785190674479799139531765288483365748995569819804572264580814538049332548181409869772109067302647385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (260592568823236016016024212785190674479799139531765288483365748995569819804572264580814538049332548181409869772109067302647385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (260592568823236016016024212785190674479799139531765288483365748995569819804572264580814538049332548181409869772109067302647385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 260592568823236016016024212785190674479799139531765288483365748995569819804572264580814538049332548181409869772109067302647385 + (1875306642149881640924253402947854870329035111495936760054819536725320862362881126208911220051958500695334458815786021846227 : Int) * 1) * (260592568823236016016024212785190674479799139531765288483365748995569819804572264580814538049332548181409869772109067302647385 : Int) = (262467875465385897656948466188138529350128174643261225243420568532295140666935145707023449269384506682105204230924853324493612 : Int) * 1 * 260592568823236016016024212785190674479799139531765288483365748995569819804572264580814538049332548181409869772109067302647385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G015082F04LogY ^ 2) * q11EdgeS000G015082F04LogH1)) = N3.frac (262467875465385897656948466188138529350128174643261225243420568532295140666935145707023449269384506682105204230924853324493612) (260592568823236016016024212785190674479799139531765288483365748995569819804572264580814538049332548181409869772109067302647385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (260592568823236016016024212785190674479799139531765288483365748995569819804572264580814538049332548181409869772109067302647385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (260592568823236016016024212785190674479799139531765288483365748995569819804572264580814538049332548181409869772109067302647385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (262467875465385897656948466188138529350128174643261225243420568532295140666935145707023449269384506682105204230924853324493612 : Int) * 260592568823236016016024212785190674479799139531765288483365748995569819804572264580814538049332548181409869772109067302647385 = (262467875465385897656948466188138529350128174643261225243420568532295140666935145707023449269384506682105204230924853324493612 : Int) * 260592568823236016016024212785190674479799139531765288483365748995569819804572264580814538049332548181409869772109067302647385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G015082F04LogY ^ 2) * q11EdgeS000G015082F04LogH1)) = q11EdgeS000G015082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082F04LogY ^ 2) 0 5 q11EdgeS000G015082F04LogH1 q11EdgeS000G015082F04LogH0 q11EdgeS000G015082F04LogH1_exact hBridge32
theorem q11EdgeS000G015082F04LogP0_exact : (q11EdgeS000G015082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G015082F04LogP0 := by
  have hBridge1 : q11EdgeS000G015082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G015082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G015082F04LogP1_exact : (q11EdgeS000G015082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G015082F04LogP1 := by
  have hBridge1 : q11EdgeS000G015082F04LogP1 = N3.frac (78474516722917972164729) (3682139682471503717253241) := rfl
  have hBridge2 : q11EdgeS000G015082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G015082F04LogY = N3.frac (-280133033973) (1918890221579) := rfl
  have hInt4 : (1918890221579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918890221579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3682139682471503717253241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280133033973 : Int) * (-280133033973 : Int) * (3682139682471503717253241 : Int) = (78474516722917972164729 : Int) * 1918890221579 * 1918890221579 := rfl
  have hBridge8 : (q11EdgeS000G015082F04LogY * q11EdgeS000G015082F04LogY) = N3.frac (78474516722917972164729) (3682139682471503717253241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082F04LogY ^ 2) = (q11EdgeS000G015082F04LogY * q11EdgeS000G015082F04LogY) := pow_two q11EdgeS000G015082F04LogY
  have hBridge10 : (q11EdgeS000G015082F04LogY ^ 2) = N3.frac (78474516722917972164729) (3682139682471503717253241) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3682139682471503717253241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3682139682471503717253241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (78474516722917972164729 : Int) * (3682139682471503717253241 : Int) = (78474516722917972164729 : Int) * 1 * 3682139682471503717253241 := rfl
  have hBridge15 : (q11EdgeS000G015082F04LogP0 * (q11EdgeS000G015082F04LogY ^ 2)) = N3.frac (78474516722917972164729) (3682139682471503717253241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3682139682471503717253241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3682139682471503717253241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (78474516722917972164729 : Int) * 3682139682471503717253241 = (78474516722917972164729 : Int) * 3682139682471503717253241 := rfl
  have hBridge19 : (q11EdgeS000G015082F04LogP0 * (q11EdgeS000G015082F04LogY ^ 2)) = q11EdgeS000G015082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082F04LogY ^ 2) 0 q11EdgeS000G015082F04LogP0 q11EdgeS000G015082F04LogP1 q11EdgeS000G015082F04LogP0_exact hBridge19
theorem q11EdgeS000G015082F04LogP2_exact : (q11EdgeS000G015082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G015082F04LogP2 := by
  have hBridge1 : q11EdgeS000G015082F04LogP2 = N3.frac (6158249774895532469267555571091893246311643441) (13558152641231346219239649213802348234657725004081) := rfl
  have hBridge2 : q11EdgeS000G015082F04LogP1 = N3.frac (78474516722917972164729) (3682139682471503717253241) := rfl
  have hBridge3 : q11EdgeS000G015082F04LogY = N3.frac (-280133033973) (1918890221579) := rfl
  have hInt4 : (1918890221579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918890221579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3682139682471503717253241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280133033973 : Int) * (-280133033973 : Int) * (3682139682471503717253241 : Int) = (78474516722917972164729 : Int) * 1918890221579 * 1918890221579 := rfl
  have hBridge8 : (q11EdgeS000G015082F04LogY * q11EdgeS000G015082F04LogY) = N3.frac (78474516722917972164729) (3682139682471503717253241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082F04LogY ^ 2) = (q11EdgeS000G015082F04LogY * q11EdgeS000G015082F04LogY) := pow_two q11EdgeS000G015082F04LogY
  have hBridge10 : (q11EdgeS000G015082F04LogY ^ 2) = N3.frac (78474516722917972164729) (3682139682471503717253241) := hBridge9.trans hBridge8
  have hInt11 : (3682139682471503717253241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3682139682471503717253241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13558152641231346219239649213802348234657725004081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (78474516722917972164729 : Int) * (78474516722917972164729 : Int) * (13558152641231346219239649213802348234657725004081 : Int) = (6158249774895532469267555571091893246311643441 : Int) * 3682139682471503717253241 * 3682139682471503717253241 := rfl
  have hBridge15 : (q11EdgeS000G015082F04LogP1 * (q11EdgeS000G015082F04LogY ^ 2)) = N3.frac (6158249774895532469267555571091893246311643441) (13558152641231346219239649213802348234657725004081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13558152641231346219239649213802348234657725004081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13558152641231346219239649213802348234657725004081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6158249774895532469267555571091893246311643441 : Int) * 13558152641231346219239649213802348234657725004081 = (6158249774895532469267555571091893246311643441 : Int) * 13558152641231346219239649213802348234657725004081 := rfl
  have hBridge19 : (q11EdgeS000G015082F04LogP1 * (q11EdgeS000G015082F04LogY ^ 2)) = q11EdgeS000G015082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082F04LogY ^ 2) 1 q11EdgeS000G015082F04LogP1 q11EdgeS000G015082F04LogP2 q11EdgeS000G015082F04LogP1_exact hBridge19
theorem q11EdgeS000G015082F04LogP3_exact : (q11EdgeS000G015082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G015082F04LogP3 := by
  have hBridge1 : q11EdgeS000G015082F04LogP3 = N3.frac (483265674943945300439433469656359681009003457131555794926492364392489) (49923011861283768625570411570205187405606259827892288073722988606835476521) := rfl
  have hBridge2 : q11EdgeS000G015082F04LogP2 = N3.frac (6158249774895532469267555571091893246311643441) (13558152641231346219239649213802348234657725004081) := rfl
  have hBridge3 : q11EdgeS000G015082F04LogY = N3.frac (-280133033973) (1918890221579) := rfl
  have hInt4 : (1918890221579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918890221579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3682139682471503717253241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280133033973 : Int) * (-280133033973 : Int) * (3682139682471503717253241 : Int) = (78474516722917972164729 : Int) * 1918890221579 * 1918890221579 := rfl
  have hBridge8 : (q11EdgeS000G015082F04LogY * q11EdgeS000G015082F04LogY) = N3.frac (78474516722917972164729) (3682139682471503717253241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082F04LogY ^ 2) = (q11EdgeS000G015082F04LogY * q11EdgeS000G015082F04LogY) := pow_two q11EdgeS000G015082F04LogY
  have hBridge10 : (q11EdgeS000G015082F04LogY ^ 2) = N3.frac (78474516722917972164729) (3682139682471503717253241) := hBridge9.trans hBridge8
  have hInt11 : (13558152641231346219239649213802348234657725004081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3682139682471503717253241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49923011861283768625570411570205187405606259827892288073722988606835476521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6158249774895532469267555571091893246311643441 : Int) * (78474516722917972164729 : Int) * (49923011861283768625570411570205187405606259827892288073722988606835476521 : Int) = (483265674943945300439433469656359681009003457131555794926492364392489 : Int) * 13558152641231346219239649213802348234657725004081 * 3682139682471503717253241 := rfl
  have hBridge15 : (q11EdgeS000G015082F04LogP2 * (q11EdgeS000G015082F04LogY ^ 2)) = N3.frac (483265674943945300439433469656359681009003457131555794926492364392489) (49923011861283768625570411570205187405606259827892288073722988606835476521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49923011861283768625570411570205187405606259827892288073722988606835476521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49923011861283768625570411570205187405606259827892288073722988606835476521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (483265674943945300439433469656359681009003457131555794926492364392489 : Int) * 49923011861283768625570411570205187405606259827892288073722988606835476521 = (483265674943945300439433469656359681009003457131555794926492364392489 : Int) * 49923011861283768625570411570205187405606259827892288073722988606835476521 := rfl
  have hBridge19 : (q11EdgeS000G015082F04LogP2 * (q11EdgeS000G015082F04LogY ^ 2)) = q11EdgeS000G015082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082F04LogY ^ 2) 2 q11EdgeS000G015082F04LogP2 q11EdgeS000G015082F04LogP3 q11EdgeS000G015082F04LogP2_exact hBridge19
theorem q11EdgeS000G015082F04LogP4_exact : (q11EdgeS000G015082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G015082F04LogP4 := by
  have hBridge1 : q11EdgeS000G015082F04LogP4 = N3.frac (37924040290000876329755150485930630398082451461343756197317126836328011992873320606318320481) (183823503042928529587792351073212242579509067490759954349132886772333234623902668466901351466654561) := rfl
  have hBridge2 : q11EdgeS000G015082F04LogP3 = N3.frac (483265674943945300439433469656359681009003457131555794926492364392489) (49923011861283768625570411570205187405606259827892288073722988606835476521) := rfl
  have hBridge3 : q11EdgeS000G015082F04LogY = N3.frac (-280133033973) (1918890221579) := rfl
  have hInt4 : (1918890221579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918890221579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3682139682471503717253241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280133033973 : Int) * (-280133033973 : Int) * (3682139682471503717253241 : Int) = (78474516722917972164729 : Int) * 1918890221579 * 1918890221579 := rfl
  have hBridge8 : (q11EdgeS000G015082F04LogY * q11EdgeS000G015082F04LogY) = N3.frac (78474516722917972164729) (3682139682471503717253241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082F04LogY ^ 2) = (q11EdgeS000G015082F04LogY * q11EdgeS000G015082F04LogY) := pow_two q11EdgeS000G015082F04LogY
  have hBridge10 : (q11EdgeS000G015082F04LogY ^ 2) = N3.frac (78474516722917972164729) (3682139682471503717253241) := hBridge9.trans hBridge8
  have hInt11 : (49923011861283768625570411570205187405606259827892288073722988606835476521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3682139682471503717253241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (183823503042928529587792351073212242579509067490759954349132886772333234623902668466901351466654561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (483265674943945300439433469656359681009003457131555794926492364392489 : Int) * (78474516722917972164729 : Int) * (183823503042928529587792351073212242579509067490759954349132886772333234623902668466901351466654561 : Int) = (37924040290000876329755150485930630398082451461343756197317126836328011992873320606318320481 : Int) * 49923011861283768625570411570205187405606259827892288073722988606835476521 * 3682139682471503717253241 := rfl
  have hBridge15 : (q11EdgeS000G015082F04LogP3 * (q11EdgeS000G015082F04LogY ^ 2)) = N3.frac (37924040290000876329755150485930630398082451461343756197317126836328011992873320606318320481) (183823503042928529587792351073212242579509067490759954349132886772333234623902668466901351466654561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (183823503042928529587792351073212242579509067490759954349132886772333234623902668466901351466654561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (183823503042928529587792351073212242579509067490759954349132886772333234623902668466901351466654561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37924040290000876329755150485930630398082451461343756197317126836328011992873320606318320481 : Int) * 183823503042928529587792351073212242579509067490759954349132886772333234623902668466901351466654561 = (37924040290000876329755150485930630398082451461343756197317126836328011992873320606318320481 : Int) * 183823503042928529587792351073212242579509067490759954349132886772333234623902668466901351466654561 := rfl
  have hBridge19 : (q11EdgeS000G015082F04LogP3 * (q11EdgeS000G015082F04LogY ^ 2)) = q11EdgeS000G015082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082F04LogY ^ 2) 3 q11EdgeS000G015082F04LogP3 q11EdgeS000G015082F04LogP4 q11EdgeS000G015082F04LogP3_exact hBridge19
theorem q11EdgeS000G015082F04LogP5_exact : (q11EdgeS000G015082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G015082F04LogP5 := by
  have hBridge1 : q11EdgeS000G015082F04LogP5 = N3.frac (2976070733938288712294306460351522032832429750982629291275250798794076746395804627194793214878842054728795146514649) (676863815125288353288374578662832920726751011770818931125625322066415116375512375534583215712552073198467194213270304682201) := rfl
  have hBridge2 : q11EdgeS000G015082F04LogP4 = N3.frac (37924040290000876329755150485930630398082451461343756197317126836328011992873320606318320481) (183823503042928529587792351073212242579509067490759954349132886772333234623902668466901351466654561) := rfl
  have hBridge3 : q11EdgeS000G015082F04LogY = N3.frac (-280133033973) (1918890221579) := rfl
  have hInt4 : (1918890221579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918890221579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3682139682471503717253241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280133033973 : Int) * (-280133033973 : Int) * (3682139682471503717253241 : Int) = (78474516722917972164729 : Int) * 1918890221579 * 1918890221579 := rfl
  have hBridge8 : (q11EdgeS000G015082F04LogY * q11EdgeS000G015082F04LogY) = N3.frac (78474516722917972164729) (3682139682471503717253241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082F04LogY ^ 2) = (q11EdgeS000G015082F04LogY * q11EdgeS000G015082F04LogY) := pow_two q11EdgeS000G015082F04LogY
  have hBridge10 : (q11EdgeS000G015082F04LogY ^ 2) = N3.frac (78474516722917972164729) (3682139682471503717253241) := hBridge9.trans hBridge8
  have hInt11 : (183823503042928529587792351073212242579509067490759954349132886772333234623902668466901351466654561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3682139682471503717253241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (676863815125288353288374578662832920726751011770818931125625322066415116375512375534583215712552073198467194213270304682201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37924040290000876329755150485930630398082451461343756197317126836328011992873320606318320481 : Int) * (78474516722917972164729 : Int) * (676863815125288353288374578662832920726751011770818931125625322066415116375512375534583215712552073198467194213270304682201 : Int) = (2976070733938288712294306460351522032832429750982629291275250798794076746395804627194793214878842054728795146514649 : Int) * 183823503042928529587792351073212242579509067490759954349132886772333234623902668466901351466654561 * 3682139682471503717253241 := rfl
  have hBridge15 : (q11EdgeS000G015082F04LogP4 * (q11EdgeS000G015082F04LogY ^ 2)) = N3.frac (2976070733938288712294306460351522032832429750982629291275250798794076746395804627194793214878842054728795146514649) (676863815125288353288374578662832920726751011770818931125625322066415116375512375534583215712552073198467194213270304682201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (676863815125288353288374578662832920726751011770818931125625322066415116375512375534583215712552073198467194213270304682201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (676863815125288353288374578662832920726751011770818931125625322066415116375512375534583215712552073198467194213270304682201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2976070733938288712294306460351522032832429750982629291275250798794076746395804627194793214878842054728795146514649 : Int) * 676863815125288353288374578662832920726751011770818931125625322066415116375512375534583215712552073198467194213270304682201 = (2976070733938288712294306460351522032832429750982629291275250798794076746395804627194793214878842054728795146514649 : Int) * 676863815125288353288374578662832920726751011770818931125625322066415116375512375534583215712552073198467194213270304682201 := rfl
  have hBridge19 : (q11EdgeS000G015082F04LogP4 * (q11EdgeS000G015082F04LogY ^ 2)) = q11EdgeS000G015082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082F04LogY ^ 2) 4 q11EdgeS000G015082F04LogP4 q11EdgeS000G015082F04LogP5 q11EdgeS000G015082F04LogP4_exact hBridge19
theorem q11EdgeS000G015082F04LogP6_exact : (q11EdgeS000G015082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G015082F04LogP6 := by
  have hBridge1 : q11EdgeS000G015082F04LogP6 = N3.frac (233545712579027000563023354004970736141210557808145762399529024140097698118340308501034694014611589178031525792516537340116619062039615121) (2492307113301879852241343174052868530546866057922765390995704956576330629731743461459437505236460871962479211587279120205533571313225060469142263441) := rfl
  have hBridge2 : q11EdgeS000G015082F04LogP5 = N3.frac (2976070733938288712294306460351522032832429750982629291275250798794076746395804627194793214878842054728795146514649) (676863815125288353288374578662832920726751011770818931125625322066415116375512375534583215712552073198467194213270304682201) := rfl
  have hBridge3 : q11EdgeS000G015082F04LogY = N3.frac (-280133033973) (1918890221579) := rfl
  have hInt4 : (1918890221579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918890221579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3682139682471503717253241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280133033973 : Int) * (-280133033973 : Int) * (3682139682471503717253241 : Int) = (78474516722917972164729 : Int) * 1918890221579 * 1918890221579 := rfl
  have hBridge8 : (q11EdgeS000G015082F04LogY * q11EdgeS000G015082F04LogY) = N3.frac (78474516722917972164729) (3682139682471503717253241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082F04LogY ^ 2) = (q11EdgeS000G015082F04LogY * q11EdgeS000G015082F04LogY) := pow_two q11EdgeS000G015082F04LogY
  have hBridge10 : (q11EdgeS000G015082F04LogY ^ 2) = N3.frac (78474516722917972164729) (3682139682471503717253241) := hBridge9.trans hBridge8
  have hInt11 : (676863815125288353288374578662832920726751011770818931125625322066415116375512375534583215712552073198467194213270304682201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3682139682471503717253241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2492307113301879852241343174052868530546866057922765390995704956576330629731743461459437505236460871962479211587279120205533571313225060469142263441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2976070733938288712294306460351522032832429750982629291275250798794076746395804627194793214878842054728795146514649 : Int) * (78474516722917972164729 : Int) * (2492307113301879852241343174052868530546866057922765390995704956576330629731743461459437505236460871962479211587279120205533571313225060469142263441 : Int) = (233545712579027000563023354004970736141210557808145762399529024140097698118340308501034694014611589178031525792516537340116619062039615121 : Int) * 676863815125288353288374578662832920726751011770818931125625322066415116375512375534583215712552073198467194213270304682201 * 3682139682471503717253241 := rfl
  have hBridge15 : (q11EdgeS000G015082F04LogP5 * (q11EdgeS000G015082F04LogY ^ 2)) = N3.frac (233545712579027000563023354004970736141210557808145762399529024140097698118340308501034694014611589178031525792516537340116619062039615121) (2492307113301879852241343174052868530546866057922765390995704956576330629731743461459437505236460871962479211587279120205533571313225060469142263441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2492307113301879852241343174052868530546866057922765390995704956576330629731743461459437505236460871962479211587279120205533571313225060469142263441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2492307113301879852241343174052868530546866057922765390995704956576330629731743461459437505236460871962479211587279120205533571313225060469142263441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (233545712579027000563023354004970736141210557808145762399529024140097698118340308501034694014611589178031525792516537340116619062039615121 : Int) * 2492307113301879852241343174052868530546866057922765390995704956576330629731743461459437505236460871962479211587279120205533571313225060469142263441 = (233545712579027000563023354004970736141210557808145762399529024140097698118340308501034694014611589178031525792516537340116619062039615121 : Int) * 2492307113301879852241343174052868530546866057922765390995704956576330629731743461459437505236460871962479211587279120205533571313225060469142263441 := rfl
  have hBridge19 : (q11EdgeS000G015082F04LogP5 * (q11EdgeS000G015082F04LogY ^ 2)) = q11EdgeS000G015082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082F04LogY ^ 2) 5 q11EdgeS000G015082F04LogP5 q11EdgeS000G015082F04LogP6 q11EdgeS000G015082F04LogP5_exact hBridge19
def q11EdgeS000G015082F04LogPositive : QI := ⟨((2124700633707 : Rat) / 549755813888), ((2124700633739 : Rat) / 549755813888)⟩
theorem q11EdgeS000G015082F04LogPositive_exact : logPos q11EdgeS000G015082F04LogArgument q11EdgeS000G015082F04LogK = q11EdgeS000G015082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G015082F04LogArgument q11EdgeS000G015082F04LogK q11EdgeS000G015082F04LogDown q11EdgeS000G015082F04LogUp q11EdgeS000G015082F04LogY q11EdgeS000G015082F04LogH0 q11EdgeS000G015082F04LogP6 q11EdgeS000G015082F04LogPositive
    q11EdgeS000G015082F04LogDown_exact q11EdgeS000G015082F04LogUp_exact q11EdgeS000G015082F04LogY_exact q11EdgeS000G015082F04LogH0_exact q11EdgeS000G015082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082F04LogDown = N3.frac (819378593803) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G015082F04LogUp = N3.frac (204844648451) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G015082F04LogY = N3.frac (-280133033973) (1918890221579) := rfl
  have hBridge7 : q11EdgeS000G015082F04LogH0 = N3.frac (262467875465385897656948466188138529350128174643261225243420568532295140666935145707023449269384506682105204230924853324493612) (260592568823236016016024212785190674479799139531765288483365748995569819804572264580814538049332548181409869772109067302647385) := rfl
  have hBridge8 : q11EdgeS000G015082F04LogP6 = N3.frac (233545712579027000563023354004970736141210557808145762399529024140097698118340308501034694014611589178031525792516537340116619062039615121) (2492307113301879852241343174052868530546866057922765390995704956576330629731743461459437505236460871962479211587279120205533571313225060469142263441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (819378593803 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 819378593802 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G015082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1918890221579 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1918890221578 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-280133033973 : Int) * 1 < (0 : Int) * 1918890221579 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 280133033972 rfl
  have hBridge16 : q11EdgeS000G015082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G015082F04LogY) = N3.frac (280133033973) (1918890221579) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-280133033973) (1918890221579))
  have hInt18 : (1918890221579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (260592568823236016016024212785190674479799139531765288483365748995569819804572264580814538049332548181409869772109067302647385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (500048532131060166056801894486003578082306231415522632726866558945808268214160775258797022469788259812882278495619902390532064455954920915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-280133033973 : Int) * (262467875465385897656948466188138529350128174643261225243420568532295140666935145707023449269384506682105204230924853324493612 : Int) * (500048532131060166056801894486003578082306231415522632726866558945808268214160775258797022469788259812882278495619902390532064455954920915 : Int) = (-73525922274566080853889045778192052452069713559245173966628739319384409388113357050133305018888132039178022687981775273560411003417480476 : Int) * 1918890221579 * 260592568823236016016024212785190674479799139531765288483365748995569819804572264580814538049332548181409869772109067302647385 := rfl
  have hBridge22 : (q11EdgeS000G015082F04LogY * q11EdgeS000G015082F04LogH0) = N3.frac (-73525922274566080853889045778192052452069713559245173966628739319384409388113357050133305018888132039178022687981775273560411003417480476) (500048532131060166056801894486003578082306231415522632726866558945808268214160775258797022469788259812882278495619902390532064455954920915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (500048532131060166056801894486003578082306231415522632726866558945808268214160775258797022469788259812882278495619902390532064455954920915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (500048532131060166056801894486003578082306231415522632726866558945808268214160775258797022469788259812882278495619902390532064455954920915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-73525922274566080853889045778192052452069713559245173966628739319384409388113357050133305018888132039178022687981775273560411003417480476 : Int) * (500048532131060166056801894486003578082306231415522632726866558945808268214160775258797022469788259812882278495619902390532064455954920915 : Int) = (-147051844549132161707778091556384104904139427118490347933257478638768818776226714100266610037776264078356045375963550547120822006834960952 : Int) * 1 * 500048532131060166056801894486003578082306231415522632726866558945808268214160775258797022469788259812882278495619902390532064455954920915 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G015082F04LogY * q11EdgeS000G015082F04LogH0)) = N3.frac (-147051844549132161707778091556384104904139427118490347933257478638768818776226714100266610037776264078356045375963550547120822006834960952) (500048532131060166056801894486003578082306231415522632726866558945808268214160775258797022469788259812882278495619902390532064455954920915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1918890221579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2492307113301879852241343174052868530546866057922765390995704956576330629731743461459437505236460871962479211587279120205533571313225060469142263441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4782463748886762087984626783042888058041631939931449529596180855562063655312709816089884481143895375389845282896895255268916490679157634296728071586374080993339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (280133033973 : Int) * (233545712579027000563023354004970736141210557808145762399529024140097698118340308501034694014611589178031525792516537340116619062039615121 : Int) * (4782463748886762087984626783042888058041631939931449529596180855562063655312709816089884481143895375389845282896895255268916490679157634296728071586374080993339 : Int) = (65423869036149064196005711355066872838316556115815577274403250118637525578524123815695652644046848069609024560100060903863211903488242897362937505733 : Int) * 1918890221579 * 2492307113301879852241343174052868530546866057922765390995704956576330629731743461459437505236460871962479211587279120205533571313225060469142263441 := rfl
  have hBridge32 : ((-q11EdgeS000G015082F04LogY) * q11EdgeS000G015082F04LogP6) = N3.frac (65423869036149064196005711355066872838316556115815577274403250118637525578524123815695652644046848069609024560100060903863211903488242897362937505733) (4782463748886762087984626783042888058041631939931449529596180855562063655312709816089884481143895375389845282896895255268916490679157634296728071586374080993339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1918890221579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1918890221579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3682139682471503717253241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-280133033973 : Int) * (-280133033973 : Int) * (3682139682471503717253241 : Int) = (78474516722917972164729 : Int) * 1918890221579 * 1918890221579 := rfl
  have hBridge37 : (q11EdgeS000G015082F04LogY * q11EdgeS000G015082F04LogY) = N3.frac (78474516722917972164729) (3682139682471503717253241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G015082F04LogY ^ 2) = (q11EdgeS000G015082F04LogY * q11EdgeS000G015082F04LogY) := pow_two q11EdgeS000G015082F04LogY
  have hBridge39 : (q11EdgeS000G015082F04LogY ^ 2) = N3.frac (78474516722917972164729) (3682139682471503717253241) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3682139682471503717253241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3682139682471503717253241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3682139682471503717253241 - (78474516722917972164729 : Int) * 1) * (3682139682471503717253241 : Int) = (3603665165748585745088512 : Int) * 1 * 3682139682471503717253241 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G015082F04LogY ^ 2)) = N3.frac (3603665165748585745088512) (3682139682471503717253241) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4782463748886762087984626783042888058041631939931449529596180855562063655312709816089884481143895375389845282896895255268916490679157634296728071586374080993339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3682139682471503717253241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4680538899803672566087685210879625533298183113949874239201170082638134812322864040164128401592608187591397692928883082657037835318201196179883725256355425026048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3603665165748585745088512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (65423869036149064196005711355066872838316556115815577274403250118637525578524123815695652644046848069609024560100060903863211903488242897362937505733 : Int) * 3682139682471503717253241 * (4680538899803672566087685210879625533298183113949874239201170082638134812322864040164128401592608187591397692928883082657037835318201196179883725256355425026048 : Int) = (65423869036149064196005711355066872838316556115815577274403250118637525578524123815695652644046848069609024560100060903863211903488242897362937505733 : Int) * 4782463748886762087984626783042888058041631939931449529596180855562063655312709816089884481143895375389845282896895255268916490679157634296728071586374080993339 * (3603665165748585745088512 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G015082F04LogY) * q11EdgeS000G015082F04LogP6) / ((1 : Rat) - (q11EdgeS000G015082F04LogY ^ 2))) = N3.frac (65423869036149064196005711355066872838316556115815577274403250118637525578524123815695652644046848069609024560100060903863211903488242897362937505733) (4680538899803672566087685210879625533298183113949874239201170082638134812322864040164128401592608187591397692928883082657037835318201196179883725256355425026048) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4680538899803672566087685210879625533298183113949874239201170082638134812322864040164128401592608187591397692928883082657037835318201196179883725256355425026048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2340269449901836283043842605439812766649091556974937119600585041319067406161432020082064200796304093795698846464441541328518917659100598089941862628177712513024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (65423869036149064196005711355066872838316556115815577274403250118637525578524123815695652644046848069609024560100060903863211903488242897362937505733 : Int) * (2340269449901836283043842605439812766649091556974937119600585041319067406161432020082064200796304093795698846464441541328518917659100598089941862628177712513024 : Int) = (65423869036149064196005711355066872838316556115815577274403250118637525578524123815695652644046848069609024560100060903863211903488242897362937505733 : Int) * 1 * 4680538899803672566087685210879625533298183113949874239201170082638134812322864040164128401592608187591397692928883082657037835318201196179883725256355425026048 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G015082F04LogY) * q11EdgeS000G015082F04LogP6) / ((1 : Rat) - (q11EdgeS000G015082F04LogY ^ 2)))) = N3.frac (65423869036149064196005711355066872838316556115815577274403250118637525578524123815695652644046848069609024560100060903863211903488242897362937505733) (2340269449901836283043842605439812766649091556974937119600585041319067406161432020082064200796304093795698846464441541328518917659100598089941862628177712513024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS000G015082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS000G015082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G015082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G015082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((204844648451 : Int) * 1099511627776 - (819378593803 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G015082F04LogUp - q11EdgeS000G015082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (819378593803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (819378593803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (819378593803 : Int) = (1 : Int) * 1099511627776 * (819378593803 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G015082F04LogUp - q11EdgeS000G015082F04LogDown) / q11EdgeS000G015082F04LogDown) = N3.frac (1) (819378593803) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (500048532131060166056801894486003578082306231415522632726866558945808268214160775258797022469788259812882278495619902390532064455954920915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2340269449901836283043842605439812766649091556974937119600585041319067406161432020082064200796304093795698846464441541328518917659100598089941862628177712513024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (151965548694924433963885883470117712120070880323047864909128898786952428971521559745588584467292473623097327692496203982371358289551986888957263807024526786560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-147051844549132161707778091556384104904139427118490347933257478638768818776226714100266610037776264078356045375963550547120822006834960952 : Int) * 2340269449901836283043842605439812766649091556974937119600585041319067406161432020082064200796304093795698846464441541328518917659100598089941862628177712513024 - (65423869036149064196005711355066872838316556115815577274403250118637525578524123815695652644046848069609024560100060903863211903488242897362937505733 : Int) * 500048532131060166056801894486003578082306231415522632726866558945808268214160775258797022469788259812882278495619902390532064455954920915) * (151965548694924433963885883470117712120070880323047864909128898786952428971521559745588584467292473623097327692496203982371358289551986888957263807024526786560 : Int) = (-44689290758235789838400551422082707944480289172805344828101805077044349038904525423904119066877278913064986100370608502005057688956830644760439082875465270973 : Int) * 500048532131060166056801894486003578082306231415522632726866558945808268214160775258797022469788259812882278495619902390532064455954920915 * 2340269449901836283043842605439812766649091556974937119600585041319067406161432020082064200796304093795698846464441541328518917659100598089941862628177712513024 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G015082F04LogY * q11EdgeS000G015082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G015082F04LogY) * q11EdgeS000G015082F04LogP6) / ((1 : Rat) - (q11EdgeS000G015082F04LogY ^ 2))))) = N3.frac (-44689290758235789838400551422082707944480289172805344828101805077044349038904525423904119066877278913064986100370608502005057688956830644760439082875465270973) (151965548694924433963885883470117712120070880323047864909128898786952428971521559745588584467292473623097327692496203982371358289551986888957263807024526786560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G015082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (151965548694924433963885883470117712120070880323047864909128898786952428971521559745588584467292473623097327692496203982371358289551986888957263807024526786560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (14492564076893275638950908991824885570532882721237932673371209982581370255615383123930796095589873659429295319795246504056106404261778534789778118803456000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-44689290758235789838400551422082707944480289172805344828101805077044349038904525423904119066877278913064986100370608502005057688956830644760439082875465270973 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 151965548694924433963885883470117712120070880323047864909128898786952428971521559745588584467292473623097327692496203982371358289551986888957263807024526786560) * (14492564076893275638950908991824885570532882721237932673371209982581370255615383123930796095589873659429295319795246504056106404261778534789778118803456000000000000000000000 : Int) = (56010976692443456417160380999821807817470000393136470356308344976931096982082139403795574057910586684351685789860779033717306135761254824939374472457984747328035314793592787 : Int) * 151965548694924433963885883470117712120070880323047864909128898786952428971521559745588584467292473623097327692496203982371358289551986888957263807024526786560 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G015082F04LogY * q11EdgeS000G015082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G015082F04LogY) * q11EdgeS000G015082F04LogP6) / ((1 : Rat) - (q11EdgeS000G015082F04LogY ^ 2))))) + ((q11EdgeS000G015082F04LogK : Rat) * L2.lo)) = N3.frac (56010976692443456417160380999821807817470000393136470356308344976931096982082139403795574057910586684351685789860779033717306135761254824939374472457984747328035314793592787) (14492564076893275638950908991824885570532882721237932673371209982581370255615383123930796095589873659429295319795246504056106404261778534789778118803456000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (500048532131060166056801894486003578082306231415522632726866558945808268214160775258797022469788259812882278495619902390532064455954920915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2340269449901836283043842605439812766649091556974937119600585041319067406161432020082064200796304093795698846464441541328518917659100598089941862628177712513024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (11701347249509181415219213027199063833245457784874685598002925206595337030807160100410321003981520468978494232322207706642594588295502990449709313140888562565120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-147051844549132161707778091556384104904139427118490347933257478638768818776226714100266610037776264078356045375963550547120822006834960952 : Int) * 2340269449901836283043842605439812766649091556974937119600585041319067406161432020082064200796304093795698846464441541328518917659100598089941862628177712513024 + (65423869036149064196005711355066872838316556115815577274403250118637525578524123815695652644046848069609024560100060903863211903488242897362937505733 : Int) * 500048532131060166056801894486003578082306231415522632726866558945808268214160775258797022469788259812882278495619902390532064455954920915) * (11701347249509181415219213027199063833245457784874685598002925206595337030807160100410321003981520468978494232322207706642594588295502990449709313140888562565120 : Int) = (-3441075387729917127195351817540311398174313537922845990605683218188382374809273201855375929992593949865535449032446609053388833011043840611671380407781450807591 : Int) * 500048532131060166056801894486003578082306231415522632726866558945808268214160775258797022469788259812882278495619902390532064455954920915 * 2340269449901836283043842605439812766649091556974937119600585041319067406161432020082064200796304093795698846464441541328518917659100598089941862628177712513024 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G015082F04LogY * q11EdgeS000G015082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G015082F04LogY) * q11EdgeS000G015082F04LogP6) / ((1 : Rat) - (q11EdgeS000G015082F04LogY ^ 2))))) = N3.frac (-3441075387729917127195351817540311398174313537922845990605683218188382374809273201855375929992593949865535449032446609053388833011043840611671380407781450807591) (11701347249509181415219213027199063833245457784874685598002925206595337030807160100410321003981520468978494232322207706642594588295502990449709313140888562565120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (11701347249509181415219213027199063833245457784874685598002925206595337030807160100410321003981520468978494232322207706642594588295502990449709313140888562565120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (819378593803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (11701347249509181415219213027199063833245457784874685598002925206595337030807160100410321003981520468978494232322207706642594588295502990449709313140888562565120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-3441075387729917127195351817540311398174313537922845990605683218188382374809273201855375929992593949865535449032446609053388833011043840611671380407781450807591 : Int) * 819378593803 + (1 : Int) * 11701347249509181415219213027199063833245457784874685598002925206595337030807160100410321003981520468978494232322207706642594588295502990449709313140888562565120) * (11701347249509181415219213027199063833245457784874685598002925206595337030807160100410321003981520468978494232322207706642594588295502990449709313140888562565120 : Int) = (-3441075387715636369389366846076682641959168956286839838891195180823621697930456435529242124419124598648929242868059164918246422637963421291134010357087191136551 : Int) * 11701347249509181415219213027199063833245457784874685598002925206595337030807160100410321003981520468978494232322207706642594588295502990449709313140888562565120 * 819378593803 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G015082F04LogY * q11EdgeS000G015082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G015082F04LogY) * q11EdgeS000G015082F04LogP6) / ((1 : Rat) - (q11EdgeS000G015082F04LogY ^ 2))))) + ((q11EdgeS000G015082F04LogUp - q11EdgeS000G015082F04LogDown) / q11EdgeS000G015082F04LogDown)) = N3.frac (-3441075387715636369389366846076682641959168956286839838891195180823621697930456435529242124419124598648929242868059164918246422637963421291134010357087191136551) (11701347249509181415219213027199063833245457784874685598002925206595337030807160100410321003981520468978494232322207706642594588295502990449709313140888562565120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G015082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (11701347249509181415219213027199063833245457784874685598002925206595337030807160100410321003981520468978494232322207706642594588295502990449709313140888562565120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1115927433920782224199219992370516188931031969535320815849583168658765509682384500542671299360420271776055739624233980812320193128156947178812915147866112000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-3441075387715636369389366846076682641959168956286839838891195180823621697930456435529242124419124598648929242868059164918246422637963421291134010357087191136551 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 11701347249509181415219213027199063833245457784874685598002925206595337030807160100410321003981520468978494232322207706642594588295502990449709313140888562565120) * (1115927433920782224199219992370516188931031969535320815849583168658765509682384500542671299360420271776055739624233980812320193128156947178812915147866112000000000000000000000 : Int) = (4312845205381901126901584980079458996090500297546590433304894303948071269268770776472682468480392491576215423350519191199833454488456803309279451581460627533915954945325872521 : Int) * 11701347249509181415219213027199063833245457784874685598002925206595337030807160100410321003981520468978494232322207706642594588295502990449709313140888562565120 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G015082F04LogY * q11EdgeS000G015082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G015082F04LogY) * q11EdgeS000G015082F04LogP6) / ((1 : Rat) - (q11EdgeS000G015082F04LogY ^ 2))))) + ((q11EdgeS000G015082F04LogUp - q11EdgeS000G015082F04LogDown) / q11EdgeS000G015082F04LogDown)) + ((q11EdgeS000G015082F04LogK : Rat) * L2.hi)) = N3.frac (4312845205381901126901584980079458996090500297546590433304894303948071269268770776472682468480392491576215423350519191199833454488456803309279451581460627533915954945325872521) (1115927433920782224199219992370516188931031969535320815849583168658765509682384500542671299360420271776055739624233980812320193128156947178812915147866112000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (14492564076893275638950908991824885570532882721237932673371209982581370255615383123930796095589873659429295319795246504056106404261778534789778118803456000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4249401267414 : Int) * 14492564076893275638950908991824885570532882721237932673371209982581370255615383123930796095589873659429295319795246504056106404261778534789778118803456000000000000000000000 ≤ (56010976692443456417160380999821807817470000393136470356308344976931096982082139403795574057910586684351685789860779033717306135761254824939374472457984747328035314793592787 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3208832299680077582380571161529695313348102298938107678059984165644004257110222932015030451691026200694494473396411516525780707962516632249497739845391608715778689662451712 rfl
  have hInt115 : (56010976692443456417160380999821807817470000393136470356308344976931096982082139403795574057910586684351685789860779033717306135761254824939374472457984747328035314793592787 : Int) * 1099511627776 < ((4249401267414 : Int)+1) * 14492564076893275638950908991824885570532882721237932673371209982581370255615383123930796095589873659429295319795246504056106404261778534789778118803456000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11283731777213198056570337830295190257184780422299824995311225816937365998505160191915765643898847458734800846398834987530325696299261902540280378958064391284221310337548287 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G015082F04LogY * q11EdgeS000G015082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G015082F04LogY) * q11EdgeS000G015082F04LogP6) / ((1 : Rat) - (q11EdgeS000G015082F04LogY ^ 2))))) + ((q11EdgeS000G015082F04LogK : Rat) * L2.lo))) = N3.frac (4249401267414) 1099511627776 := root129_rdn_cert (4249401267414 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1115927433920782224199219992370516188931031969535320815849583168658765509682384500542671299360420271776055739624233980812320193128156947178812915147866112000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4249401267478 : Int)-1) * 1115927433920782224199219992370516188931031969535320815849583168658765509682384500542671299360420271776055739624233980812320193128156947178812915147866112000000000000000000000 < (4312845205381901126901584980079458996090500297546590433304894303948071269268770776472682468480392491576215423350519191199833454488456803309279451581460627533915954945325872521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42996645593827867528731564637953284664060930813071960890325698907949376411530690493759219756918234745745961769129308752796370216772384400842838774336845512727178332178743295 rfl
  have hInt119 : (4312845205381901126901584980079458996090500297546590433304894303948071269268770776472682468480392491576215423350519191199833454488456803309279451581460627533915954945325872521 : Int) * 1099511627776 ≤ (4249401267478 : Int) * 1115927433920782224199219992370516188931031969535320815849583168658765509682384500542671299360420271776055739624233980812320193128156947178812915147866112000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1072930788326954356670488427732562904266971038722248854959257469750816133270853810048912079603502037030309777855104672059523822911384562777970076373529266487272821667821256704 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G015082F04LogY * q11EdgeS000G015082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G015082F04LogY) * q11EdgeS000G015082F04LogP6) / ((1 : Rat) - (q11EdgeS000G015082F04LogY ^ 2))))) + ((q11EdgeS000G015082F04LogUp - q11EdgeS000G015082F04LogDown) / q11EdgeS000G015082F04LogDown)) + ((q11EdgeS000G015082F04LogK : Rat) * L2.hi))) = N3.frac (4249401267478) 1099511627776 := root129_rup_cert (4249401267478 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G015082F04LogPositive.lo = N3.frac (2124700633707) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G015082F04LogPositive.hi = N3.frac (2124700633739) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4249401267414 : Int) * 549755813888 = (2124700633707 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G015082F04LogY * q11EdgeS000G015082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G015082F04LogY) * q11EdgeS000G015082F04LogP6) / ((1 : Rat) - (q11EdgeS000G015082F04LogY ^ 2))))) + ((q11EdgeS000G015082F04LogK : Rat) * L2.lo))) = q11EdgeS000G015082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4249401267478 : Int) * 549755813888 = (2124700633739 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G015082F04LogY * q11EdgeS000G015082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G015082F04LogY) * q11EdgeS000G015082F04LogP6) / ((1 : Rat) - (q11EdgeS000G015082F04LogY ^ 2))))) + ((q11EdgeS000G015082F04LogUp - q11EdgeS000G015082F04LogDown) / q11EdgeS000G015082F04LogDown)) + ((q11EdgeS000G015082F04LogK : Rat) * L2.hi))) = q11EdgeS000G015082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G015082F04LogValue : QI := ⟨((2124700633707 : Rat) / 549755813888), ((2124700633739 : Rat) / 549755813888)⟩
theorem q11EdgeS000G015082F04LogValue_exact : logI q11EdgeS000G015082F04LogArgument = q11EdgeS000G015082F04LogValue := by
  refine q11LogI082_exact q11EdgeS000G015082F04LogArgument q11EdgeS000G015082F04LogK q11EdgeS000G015082F04LogPositive q11EdgeS000G015082F04LogValue q11EdgeS000G015082F04LogK_exact q11EdgeS000G015082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082F04LogArgument = N3.frac (1192689876599923706146432181442150778982557241) (25007067809707036093241710360074456025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25007067809707036093241710360074456025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25007067809707036093241710360074456024999999 rfl
  have hInt7 : (0 : Int) * 25007067809707036093241710360074456025000000 < (1192689876599923706146432181442150778982557241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1192689876599923706146432181442150778982557240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G015082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G015082F04LogPositive.lo = N3.frac (2124700633707) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G015082F04LogPositive.hi = N3.frac (2124700633739) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G015082F04LogValue.lo = N3.frac (2124700633707) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G015082F04LogValue.hi = N3.frac (2124700633739) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2124700633707 : Int) * 549755813888 = (2124700633707 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G015082F04LogPositive.lo = q11EdgeS000G015082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2124700633739 : Int) * 549755813888 = (2124700633739 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G015082F04LogPositive.hi = q11EdgeS000G015082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G015082F04AtanMagnitude : Rat := ((34535074138607454015829 : Rat) / 136128030950000000000)
def q11EdgeS000G015082F04AtanReduced : Rat := ((136128030950000000000 : Rat) / 34535074138607454015829)
def q11EdgeS000G015082F04AtanRatio : Rat := ((136128030950000000000 : Rat) / 34535074138607454015829)
def q11EdgeS000G015082F04AtanDown : Rat := ((2166990467 : Rat) / 549755813888)
def q11EdgeS000G015082F04AtanUp : Rat := ((4333980935 : Rat) / 1099511627776)
def q11EdgeS000G015082F04AtanIndex : Nat := 0
theorem q11EdgeS000G015082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G015082F04AtanArgument = q11EdgeS000G015082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G015082F04AtanArgument = N3.frac (34535074138607454015829) (136128030950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (136128030950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136128030949999999999 rfl
  have hInt5 : (0 : Int) * 136128030950000000000 ≤ (34535074138607454015829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34535074138607454015829 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G015082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G015082F04AtanMagnitude = N3.frac (34535074138607454015829) (136128030950000000000) := rfl
  have hInt8 : (136128030950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (136128030950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34535074138607454015829 : Int) * 136128030950000000000 = (34535074138607454015829 : Int) * 136128030950000000000 := rfl
  have hBridge11 : q11EdgeS000G015082F04AtanArgument = q11EdgeS000G015082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G015082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G015082F04AtanMagnitude = q11EdgeS000G015082F04AtanReduced := by
  have hBridge1 : q11EdgeS000G015082F04AtanMagnitude = N3.frac (34535074138607454015829) (136128030950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (136128030950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136128030949999999999 rfl
  have hInt5 : (1 : Int) * 136128030950000000000 < (34535074138607454015829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34398946107657454015828 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G015082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (136128030950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34535074138607454015829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34535074138607454015829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 136128030950000000000 * (34535074138607454015829 : Int) = (136128030950000000000 : Int) * 1 * (34535074138607454015829 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G015082F04AtanMagnitude) = N3.frac (136128030950000000000) (34535074138607454015829) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G015082F04AtanReduced = N3.frac (136128030950000000000) (34535074138607454015829) := rfl
  have hInt14 : (34535074138607454015829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34535074138607454015829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (136128030950000000000 : Int) * 34535074138607454015829 = (136128030950000000000 : Int) * 34535074138607454015829 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G015082F04AtanMagnitude) = q11EdgeS000G015082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G015082F04AtanIndex_exact : atIdx q11EdgeS000G015082F04AtanReduced = q11EdgeS000G015082F04AtanIndex := by
  have hBridge1 : q11EdgeS000G015082F04AtanReduced = N3.frac (136128030950000000000) (34535074138607454015829) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (34535074138607454015829 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34535074138607454015828 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (136128030950000000000 : Int) * 8 < (1 : Int) * 34535074138607454015829 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33446049891007454015828 rfl
  have hBridge13 : q11EdgeS000G015082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G015082F04AtanIndex]
theorem q11EdgeS000G015082F04AtanRatio_exact : (q11EdgeS000G015082F04AtanReduced - (q11EdgeS000G015082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G015082F04AtanReduced * ((q11EdgeS000G015082F04AtanIndex : Rat) / 4)) = q11EdgeS000G015082F04AtanRatio := by
  have hBridge1 : q11EdgeS000G015082F04AtanReduced = N3.frac (136128030950000000000) (34535074138607454015829) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G015082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G015082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G015082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G015082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (34535074138607454015829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34535074138607454015829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((136128030950000000000 : Int) * 1 - (0 : Int) * 34535074138607454015829) * (34535074138607454015829 : Int) = (136128030950000000000 : Int) * 34535074138607454015829 * 1 := rfl
  have hBridge16 : (q11EdgeS000G015082F04AtanReduced - ((q11EdgeS000G015082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (136128030950000000000) (34535074138607454015829) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (34535074138607454015829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (136128030950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 34535074138607454015829 * 1 := rfl
  have hBridge22 : (q11EdgeS000G015082F04AtanReduced * ((q11EdgeS000G015082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G015082F04AtanReduced * ((q11EdgeS000G015082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (34535074138607454015829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34535074138607454015829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (136128030950000000000 : Int) * 1 * (34535074138607454015829 : Int) = (136128030950000000000 : Int) * 34535074138607454015829 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G015082F04AtanReduced - ((q11EdgeS000G015082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G015082F04AtanReduced * ((q11EdgeS000G015082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (136128030950000000000) (34535074138607454015829) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G015082F04AtanRatio = N3.frac (136128030950000000000) (34535074138607454015829) := rfl
  have hInt35 : (34535074138607454015829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34535074138607454015829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (136128030950000000000 : Int) * 34535074138607454015829 = (136128030950000000000 : Int) * 34535074138607454015829 := rfl
  have hBridge38 : ((q11EdgeS000G015082F04AtanReduced - ((q11EdgeS000G015082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G015082F04AtanReduced * ((q11EdgeS000G015082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G015082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G015082F04AtanDown_exact : rdn q11EdgeS000G015082F04AtanRatio = q11EdgeS000G015082F04AtanDown := by
  have hBridge1 : q11EdgeS000G015082F04AtanRatio = N3.frac (136128030950000000000) (34535074138607454015829) := rfl
  have hInt2 : 0 < (34535074138607454015829 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (4333980934 : Int) * 34535074138607454015829 ≤ (136128030950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24775028652315379795714 rfl
  have hInt4 : (136128030950000000000 : Int) * 1099511627776 < ((4333980934 : Int)+1) * 34535074138607454015829 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9760045486292074220114 rfl
  have hBridge5 : (rdn q11EdgeS000G015082F04AtanRatio) = N3.frac (4333980934) 1099511627776 := root129_rdn_cert (4333980934 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G015082F04AtanDown = N3.frac (2166990467) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4333980934 : Int) * 549755813888 = (2166990467 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G015082F04AtanRatio) = q11EdgeS000G015082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G015082F04AtanUp_exact : rup q11EdgeS000G015082F04AtanRatio = q11EdgeS000G015082F04AtanUp := by
  have hBridge1 : q11EdgeS000G015082F04AtanRatio = N3.frac (136128030950000000000) (34535074138607454015829) := rfl
  have hInt2 : 0 < (34535074138607454015829 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((4333980935 : Int)-1) * 34535074138607454015829 < (136128030950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24775028652315379795713 rfl
  have hInt4 : (136128030950000000000 : Int) * 1099511627776 ≤ (4333980935 : Int) * 34535074138607454015829 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9760045486292074220115 rfl
  have hBridge5 : (rup q11EdgeS000G015082F04AtanRatio) = N3.frac (4333980935) 1099511627776 := root129_rup_cert (4333980935 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G015082F04AtanUp = N3.frac (4333980935) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4333980935 : Int) * 1099511627776 = (4333980935 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G015082F04AtanRatio) = q11EdgeS000G015082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G015082F04AtanH0 : Rat := ((8737743640778091391075466372013124417842817985422157911852932754943782266402231116146909537731285226528670740282162715917 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS000G015082F04AtanH1 : Rat := ((9636882921446834018310249707217328613857411725395672744878352626195837131404822566808908005858587 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS000G015082F04AtanH2 : Rat := ((19131428552144614062000612148072298521656952805825989633754561019054807037 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G015082F04AtanH3 : Rat := ((9042932101442601608906084650848894743032789980655 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G015082F04AtanH4 : Rat := ((3324503741311073610539183 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G015082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G015082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G015082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G015082F04AtanP1 : Rat := ((4695847684068878089 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G015082F04AtanP2 : Rat := ((22050985471975045885422735943144291921 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G015082F04AtanP3 : Rat := ((103548069060010495866732488155832909903963152442776618969 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G015082F04AtanP4 : Rat := ((486245960285254537147980876429368333521894936857245684181603253164465870241 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G015082F04AtanP5 : Rat := ((2283336966493360190145256191254471911528729936822526147592679820309149088902395983691922049449 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G015082F04AtanP6 : Rat := ((10722202606056702937066520590374854859264265911259801715847954042750969649544783860530302068291594881619010622961 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G015082F04AtanH6_exact : hsum (-q11EdgeS000G015082F04AtanDown ^ 2) 6 0 = q11EdgeS000G015082F04AtanH6 := by
  have hBridge1 : q11EdgeS000G015082F04AtanDown = N3.frac (2166990467) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2166990467 : Int) * (2166990467 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4695847684068878089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G015082F04AtanDown * q11EdgeS000G015082F04AtanDown) = N3.frac (4695847684068878089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082F04AtanDown ^ 2) = (q11EdgeS000G015082F04AtanDown * q11EdgeS000G015082F04AtanDown) := pow_two q11EdgeS000G015082F04AtanDown
  have hBridge8 : (q11EdgeS000G015082F04AtanDown ^ 2) = N3.frac (4695847684068878089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082F04AtanDown ^ 2)) = N3.frac (-4695847684068878089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4695847684068878089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G015082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G015082F04AtanH5_exact : hsum (-q11EdgeS000G015082F04AtanDown ^ 2) 5 1 = q11EdgeS000G015082F04AtanH5 := by
  have hBridge1 : q11EdgeS000G015082F04AtanDown = N3.frac (2166990467) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2166990467 : Int) * (2166990467 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4695847684068878089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G015082F04AtanDown * q11EdgeS000G015082F04AtanDown) = N3.frac (4695847684068878089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082F04AtanDown ^ 2) = (q11EdgeS000G015082F04AtanDown * q11EdgeS000G015082F04AtanDown) := pow_two q11EdgeS000G015082F04AtanDown
  have hBridge8 : (q11EdgeS000G015082F04AtanDown ^ 2) = N3.frac (4695847684068878089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082F04AtanDown ^ 2)) = N3.frac (-4695847684068878089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4695847684068878089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4695847684068878089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G015082F04AtanDown ^ 2)) * q11EdgeS000G015082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G015082F04AtanDown ^ 2)) * q11EdgeS000G015082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G015082F04AtanDown ^ 2)) * q11EdgeS000G015082F04AtanH6)) = q11EdgeS000G015082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082F04AtanDown ^ 2) 5 0 q11EdgeS000G015082F04AtanH6 q11EdgeS000G015082F04AtanH5 q11EdgeS000G015082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_474075a09a885696 : q11EdgeS000G015082F04AtanH4 = N3.frac (3324503741311073610539183) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G015082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082F04AtanH4_exact : hsum (-q11EdgeS000G015082F04AtanDown ^ 2) 4 2 = q11EdgeS000G015082F04AtanH4 := by
  have hBridge1 : q11EdgeS000G015082F04AtanDown = N3.frac (2166990467) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2166990467 : Int) * (2166990467 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4695847684068878089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G015082F04AtanDown * q11EdgeS000G015082F04AtanDown) = N3.frac (4695847684068878089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082F04AtanDown ^ 2) = (q11EdgeS000G015082F04AtanDown * q11EdgeS000G015082F04AtanDown) := pow_two q11EdgeS000G015082F04AtanDown
  have hBridge8 : (q11EdgeS000G015082F04AtanDown ^ 2) = N3.frac (4695847684068878089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082F04AtanDown ^ 2)) = N3.frac (-4695847684068878089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4695847684068878089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082F04AtanH4 = N3.frac (3324503741311073610539183) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_474075a09a885696
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4695847684068878089 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-4695847684068878089 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G015082F04AtanDown ^ 2)) * q11EdgeS000G015082F04AtanH5) = N3.frac (-4695847684068878089) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-4695847684068878089 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324503741311073610539183 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G015082F04AtanDown ^ 2)) * q11EdgeS000G015082F04AtanH5)) = N3.frac (3324503741311073610539183) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324503741311073610539183 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324503741311073610539183 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G015082F04AtanDown ^ 2)) * q11EdgeS000G015082F04AtanH5)) = q11EdgeS000G015082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082F04AtanDown ^ 2) 4 1 q11EdgeS000G015082F04AtanH5 q11EdgeS000G015082F04AtanH4 q11EdgeS000G015082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0d4a2b34e5349d03 : q11EdgeS000G015082F04AtanH3 = N3.frac (9042932101442601608906084650848894743032789980655) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G015082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082F04AtanH3_exact : hsum (-q11EdgeS000G015082F04AtanDown ^ 2) 3 3 = q11EdgeS000G015082F04AtanH3 := by
  have hBridge1 : q11EdgeS000G015082F04AtanDown = N3.frac (2166990467) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2166990467 : Int) * (2166990467 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4695847684068878089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G015082F04AtanDown * q11EdgeS000G015082F04AtanDown) = N3.frac (4695847684068878089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082F04AtanDown ^ 2) = (q11EdgeS000G015082F04AtanDown * q11EdgeS000G015082F04AtanDown) := pow_two q11EdgeS000G015082F04AtanDown
  have hBridge8 : (q11EdgeS000G015082F04AtanDown ^ 2) = N3.frac (4695847684068878089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082F04AtanDown ^ 2)) = N3.frac (-4695847684068878089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4695847684068878089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082F04AtanH3 = N3.frac (9042932101442601608906084650848894743032789980655) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0d4a2b34e5349d03
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082F04AtanH4 = N3.frac (3324503741311073610539183) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_474075a09a885696
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4695847684068878089 : Int) * (3324503741311073610539183 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-15611363194313925602178797586634441184661287 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G015082F04AtanDown ^ 2)) * q11EdgeS000G015082F04AtanH4) = N3.frac (-15611363194313925602178797586634441184661287) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-15611363194313925602178797586634441184661287 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9042932101442601608906084650848894743032789980655 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G015082F04AtanDown ^ 2)) * q11EdgeS000G015082F04AtanH4)) = N3.frac (9042932101442601608906084650848894743032789980655) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9042932101442601608906084650848894743032789980655 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9042932101442601608906084650848894743032789980655 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G015082F04AtanDown ^ 2)) * q11EdgeS000G015082F04AtanH4)) = q11EdgeS000G015082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082F04AtanDown ^ 2) 3 2 q11EdgeS000G015082F04AtanH4 q11EdgeS000G015082F04AtanH3 q11EdgeS000G015082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b2b19180a7f36fe1 : q11EdgeS000G015082F04AtanH2 = N3.frac (19131428552144614062000612148072298521656952805825989633754561019054807037) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G015082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082F04AtanH2_exact : hsum (-q11EdgeS000G015082F04AtanDown ^ 2) 2 4 = q11EdgeS000G015082F04AtanH2 := by
  have hBridge1 : q11EdgeS000G015082F04AtanDown = N3.frac (2166990467) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2166990467 : Int) * (2166990467 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4695847684068878089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G015082F04AtanDown * q11EdgeS000G015082F04AtanDown) = N3.frac (4695847684068878089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082F04AtanDown ^ 2) = (q11EdgeS000G015082F04AtanDown * q11EdgeS000G015082F04AtanDown) := pow_two q11EdgeS000G015082F04AtanDown
  have hBridge8 : (q11EdgeS000G015082F04AtanDown ^ 2) = N3.frac (4695847684068878089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082F04AtanDown ^ 2)) = N3.frac (-4695847684068878089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4695847684068878089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082F04AtanH2 = N3.frac (19131428552144614062000612148072298521656952805825989633754561019054807037) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b2b19180a7f36fe1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082F04AtanH3 = N3.frac (9042932101442601608906084650848894743032789980655) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0d4a2b34e5349d03
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4695847684068878089 : Int) * (9042932101442601608906084650848894743032789980655 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-42464231765751353706220431923206507504253006064379431191225863368295 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G015082F04AtanDown ^ 2)) * q11EdgeS000G015082F04AtanH3) = N3.frac (-42464231765751353706220431923206507504253006064379431191225863368295) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-42464231765751353706220431923206507504253006064379431191225863368295 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19131428552144614062000612148072298521656952805825989633754561019054807037 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G015082F04AtanDown ^ 2)) * q11EdgeS000G015082F04AtanH3)) = N3.frac (19131428552144614062000612148072298521656952805825989633754561019054807037) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19131428552144614062000612148072298521656952805825989633754561019054807037 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19131428552144614062000612148072298521656952805825989633754561019054807037 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G015082F04AtanDown ^ 2)) * q11EdgeS000G015082F04AtanH3)) = q11EdgeS000G015082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082F04AtanDown ^ 2) 2 3 q11EdgeS000G015082F04AtanH3 q11EdgeS000G015082F04AtanH2 q11EdgeS000G015082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b032707eb9466799 : q11EdgeS000G015082F04AtanH1 = N3.frac (9636882921446834018310249707217328613857411725395672744878352626195837131404822566808908005858587) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G015082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082F04AtanH1_exact : hsum (-q11EdgeS000G015082F04AtanDown ^ 2) 1 5 = q11EdgeS000G015082F04AtanH1 := by
  have hBridge1 : q11EdgeS000G015082F04AtanDown = N3.frac (2166990467) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2166990467 : Int) * (2166990467 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4695847684068878089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G015082F04AtanDown * q11EdgeS000G015082F04AtanDown) = N3.frac (4695847684068878089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082F04AtanDown ^ 2) = (q11EdgeS000G015082F04AtanDown * q11EdgeS000G015082F04AtanDown) := pow_two q11EdgeS000G015082F04AtanDown
  have hBridge8 : (q11EdgeS000G015082F04AtanDown ^ 2) = N3.frac (4695847684068878089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082F04AtanDown ^ 2)) = N3.frac (-4695847684068878089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4695847684068878089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082F04AtanH1 = N3.frac (9636882921446834018310249707217328613857411725395672744878352626195837131404822566808908005858587) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b032707eb9466799
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082F04AtanH2 = N3.frac (19131428552144614062000612148072298521656952805825989633754561019054807037) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b2b19180a7f36fe1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4695847684068878089 : Int) * (19131428552144614062000612148072298521656952805825989633754561019054807037 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-89838274459517495414631164830340697759068830631744531151502845818272019551789740002972312293 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G015082F04AtanDown ^ 2)) * q11EdgeS000G015082F04AtanH2) = N3.frac (-89838274459517495414631164830340697759068830631744531151502845818272019551789740002972312293) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-89838274459517495414631164830340697759068830631744531151502845818272019551789740002972312293 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9636882921446834018310249707217328613857411725395672744878352626195837131404822566808908005858587 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G015082F04AtanDown ^ 2)) * q11EdgeS000G015082F04AtanH2)) = N3.frac (9636882921446834018310249707217328613857411725395672744878352626195837131404822566808908005858587) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9636882921446834018310249707217328613857411725395672744878352626195837131404822566808908005858587 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9636882921446834018310249707217328613857411725395672744878352626195837131404822566808908005858587 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G015082F04AtanDown ^ 2)) * q11EdgeS000G015082F04AtanH2)) = q11EdgeS000G015082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082F04AtanDown ^ 2) 1 4 q11EdgeS000G015082F04AtanH2 q11EdgeS000G015082F04AtanH1 q11EdgeS000G015082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6f9b50635cb6285c : q11EdgeS000G015082F04AtanH0 = N3.frac (8737743640778091391075466372013124417842817985422157911852932754943782266402231116146909537731285226528670740282162715917) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G015082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082F04AtanH0_exact : hsum (-q11EdgeS000G015082F04AtanDown ^ 2) 0 6 = q11EdgeS000G015082F04AtanH0 := by
  have hBridge1 : q11EdgeS000G015082F04AtanDown = N3.frac (2166990467) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2166990467 : Int) * (2166990467 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4695847684068878089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G015082F04AtanDown * q11EdgeS000G015082F04AtanDown) = N3.frac (4695847684068878089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082F04AtanDown ^ 2) = (q11EdgeS000G015082F04AtanDown * q11EdgeS000G015082F04AtanDown) := pow_two q11EdgeS000G015082F04AtanDown
  have hBridge8 : (q11EdgeS000G015082F04AtanDown ^ 2) = N3.frac (4695847684068878089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082F04AtanDown ^ 2)) = N3.frac (-4695847684068878089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4695847684068878089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082F04AtanH0 = N3.frac (8737743640778091391075466372013124417842817985422157911852932754943782266402231116146909537731285226528670740282162715917) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6f9b50635cb6285c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082F04AtanH1 = N3.frac (9636882921446834018310249707217328613857411725395672744878352626195837131404822566808908005858587) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b032707eb9466799
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4695847684068878089 : Int) * (9636882921446834018310249707217328613857411725395672744878352626195837131404822566808908005858587 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-45253334348319039533560594723379571664995196259541231280790381748993644990309040318146951993665976607082848276800243 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G015082F04AtanDown ^ 2)) * q11EdgeS000G015082F04AtanH1) = N3.frac (-45253334348319039533560594723379571664995196259541231280790381748993644990309040318146951993665976607082848276800243) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-45253334348319039533560594723379571664995196259541231280790381748993644990309040318146951993665976607082848276800243 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8737743640778091391075466372013124417842817985422157911852932754943782266402231116146909537731285226528670740282162715917 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G015082F04AtanDown ^ 2)) * q11EdgeS000G015082F04AtanH1)) = N3.frac (8737743640778091391075466372013124417842817985422157911852932754943782266402231116146909537731285226528670740282162715917) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8737743640778091391075466372013124417842817985422157911852932754943782266402231116146909537731285226528670740282162715917 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8737743640778091391075466372013124417842817985422157911852932754943782266402231116146909537731285226528670740282162715917 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G015082F04AtanDown ^ 2)) * q11EdgeS000G015082F04AtanH1)) = q11EdgeS000G015082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082F04AtanDown ^ 2) 0 5 q11EdgeS000G015082F04AtanH1 q11EdgeS000G015082F04AtanH0 q11EdgeS000G015082F04AtanH1_exact hBridge33
theorem q11EdgeS000G015082F04AtanP0_exact : (q11EdgeS000G015082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G015082F04AtanP0 := by
  have hBridge1 : q11EdgeS000G015082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G015082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3dee4184bbc28763 : q11EdgeS000G015082F04AtanP1 = N3.frac (4695847684068878089) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G015082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082F04AtanP1_exact : (q11EdgeS000G015082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G015082F04AtanP1 := by
  have hBridge1 : q11EdgeS000G015082F04AtanP1 = N3.frac (4695847684068878089) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3dee4184bbc28763
  have hBridge2 : q11EdgeS000G015082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G015082F04AtanDown = N3.frac (2166990467) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2166990467 : Int) * (2166990467 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4695847684068878089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G015082F04AtanDown * q11EdgeS000G015082F04AtanDown) = N3.frac (4695847684068878089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082F04AtanDown ^ 2) = (q11EdgeS000G015082F04AtanDown * q11EdgeS000G015082F04AtanDown) := pow_two q11EdgeS000G015082F04AtanDown
  have hBridge10 : (q11EdgeS000G015082F04AtanDown ^ 2) = N3.frac (4695847684068878089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4695847684068878089 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4695847684068878089 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082F04AtanP0 * (q11EdgeS000G015082F04AtanDown ^ 2)) = N3.frac (4695847684068878089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4695847684068878089 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (4695847684068878089 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082F04AtanP0 * (q11EdgeS000G015082F04AtanDown ^ 2)) = q11EdgeS000G015082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082F04AtanDown ^ 2) 0 q11EdgeS000G015082F04AtanP0 q11EdgeS000G015082F04AtanP1 q11EdgeS000G015082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6ac54bcdeb9007af : q11EdgeS000G015082F04AtanP2 = N3.frac (22050985471975045885422735943144291921) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G015082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082F04AtanP2_exact : (q11EdgeS000G015082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G015082F04AtanP2 := by
  have hBridge1 : q11EdgeS000G015082F04AtanP2 = N3.frac (22050985471975045885422735943144291921) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6ac54bcdeb9007af
  have hBridge2 : q11EdgeS000G015082F04AtanP1 = N3.frac (4695847684068878089) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3dee4184bbc28763
  have hBridge3 : q11EdgeS000G015082F04AtanDown = N3.frac (2166990467) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2166990467 : Int) * (2166990467 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4695847684068878089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G015082F04AtanDown * q11EdgeS000G015082F04AtanDown) = N3.frac (4695847684068878089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082F04AtanDown ^ 2) = (q11EdgeS000G015082F04AtanDown * q11EdgeS000G015082F04AtanDown) := pow_two q11EdgeS000G015082F04AtanDown
  have hBridge10 : (q11EdgeS000G015082F04AtanDown ^ 2) = N3.frac (4695847684068878089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4695847684068878089 : Int) * (4695847684068878089 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (22050985471975045885422735943144291921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082F04AtanP1 * (q11EdgeS000G015082F04AtanDown ^ 2)) = N3.frac (22050985471975045885422735943144291921) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22050985471975045885422735943144291921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (22050985471975045885422735943144291921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082F04AtanP1 * (q11EdgeS000G015082F04AtanDown ^ 2)) = q11EdgeS000G015082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082F04AtanDown ^ 2) 1 q11EdgeS000G015082F04AtanP1 q11EdgeS000G015082F04AtanP2 q11EdgeS000G015082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_967948071eb97e9b : q11EdgeS000G015082F04AtanP3 = N3.frac (103548069060010495866732488155832909903963152442776618969) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G015082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082F04AtanP3_exact : (q11EdgeS000G015082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G015082F04AtanP3 := by
  have hBridge1 : q11EdgeS000G015082F04AtanP3 = N3.frac (103548069060010495866732488155832909903963152442776618969) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_967948071eb97e9b
  have hBridge2 : q11EdgeS000G015082F04AtanP2 = N3.frac (22050985471975045885422735943144291921) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6ac54bcdeb9007af
  have hBridge3 : q11EdgeS000G015082F04AtanDown = N3.frac (2166990467) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2166990467 : Int) * (2166990467 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4695847684068878089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G015082F04AtanDown * q11EdgeS000G015082F04AtanDown) = N3.frac (4695847684068878089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082F04AtanDown ^ 2) = (q11EdgeS000G015082F04AtanDown * q11EdgeS000G015082F04AtanDown) := pow_two q11EdgeS000G015082F04AtanDown
  have hBridge10 : (q11EdgeS000G015082F04AtanDown ^ 2) = N3.frac (4695847684068878089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22050985471975045885422735943144291921 : Int) * (4695847684068878089 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (103548069060010495866732488155832909903963152442776618969 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082F04AtanP2 * (q11EdgeS000G015082F04AtanDown ^ 2)) = N3.frac (103548069060010495866732488155832909903963152442776618969) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (103548069060010495866732488155832909903963152442776618969 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (103548069060010495866732488155832909903963152442776618969 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082F04AtanP2 * (q11EdgeS000G015082F04AtanDown ^ 2)) = q11EdgeS000G015082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082F04AtanDown ^ 2) 2 q11EdgeS000G015082F04AtanP2 q11EdgeS000G015082F04AtanP3 q11EdgeS000G015082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_cc92db9d113d871e : q11EdgeS000G015082F04AtanP4 = N3.frac (486245960285254537147980876429368333521894936857245684181603253164465870241) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G015082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082F04AtanP4_exact : (q11EdgeS000G015082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G015082F04AtanP4 := by
  have hBridge1 : q11EdgeS000G015082F04AtanP4 = N3.frac (486245960285254537147980876429368333521894936857245684181603253164465870241) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_cc92db9d113d871e
  have hBridge2 : q11EdgeS000G015082F04AtanP3 = N3.frac (103548069060010495866732488155832909903963152442776618969) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_967948071eb97e9b
  have hBridge3 : q11EdgeS000G015082F04AtanDown = N3.frac (2166990467) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2166990467 : Int) * (2166990467 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4695847684068878089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G015082F04AtanDown * q11EdgeS000G015082F04AtanDown) = N3.frac (4695847684068878089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082F04AtanDown ^ 2) = (q11EdgeS000G015082F04AtanDown * q11EdgeS000G015082F04AtanDown) := pow_two q11EdgeS000G015082F04AtanDown
  have hBridge10 : (q11EdgeS000G015082F04AtanDown ^ 2) = N3.frac (4695847684068878089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (103548069060010495866732488155832909903963152442776618969 : Int) * (4695847684068878089 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (486245960285254537147980876429368333521894936857245684181603253164465870241 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082F04AtanP3 * (q11EdgeS000G015082F04AtanDown ^ 2)) = N3.frac (486245960285254537147980876429368333521894936857245684181603253164465870241) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (486245960285254537147980876429368333521894936857245684181603253164465870241 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (486245960285254537147980876429368333521894936857245684181603253164465870241 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082F04AtanP3 * (q11EdgeS000G015082F04AtanDown ^ 2)) = q11EdgeS000G015082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082F04AtanDown ^ 2) 3 q11EdgeS000G015082F04AtanP3 q11EdgeS000G015082F04AtanP4 q11EdgeS000G015082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a9fe8a3642b624b1 : q11EdgeS000G015082F04AtanP5 = N3.frac (2283336966493360190145256191254471911528729936822526147592679820309149088902395983691922049449) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G015082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082F04AtanP5_exact : (q11EdgeS000G015082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G015082F04AtanP5 := by
  have hBridge1 : q11EdgeS000G015082F04AtanP5 = N3.frac (2283336966493360190145256191254471911528729936822526147592679820309149088902395983691922049449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a9fe8a3642b624b1
  have hBridge2 : q11EdgeS000G015082F04AtanP4 = N3.frac (486245960285254537147980876429368333521894936857245684181603253164465870241) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_cc92db9d113d871e
  have hBridge3 : q11EdgeS000G015082F04AtanDown = N3.frac (2166990467) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2166990467 : Int) * (2166990467 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4695847684068878089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G015082F04AtanDown * q11EdgeS000G015082F04AtanDown) = N3.frac (4695847684068878089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082F04AtanDown ^ 2) = (q11EdgeS000G015082F04AtanDown * q11EdgeS000G015082F04AtanDown) := pow_two q11EdgeS000G015082F04AtanDown
  have hBridge10 : (q11EdgeS000G015082F04AtanDown ^ 2) = N3.frac (4695847684068878089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (486245960285254537147980876429368333521894936857245684181603253164465870241 : Int) * (4695847684068878089 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (2283336966493360190145256191254471911528729936822526147592679820309149088902395983691922049449 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082F04AtanP4 * (q11EdgeS000G015082F04AtanDown ^ 2)) = N3.frac (2283336966493360190145256191254471911528729936822526147592679820309149088902395983691922049449) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2283336966493360190145256191254471911528729936822526147592679820309149088902395983691922049449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (2283336966493360190145256191254471911528729936822526147592679820309149088902395983691922049449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082F04AtanP4 * (q11EdgeS000G015082F04AtanDown ^ 2)) = q11EdgeS000G015082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082F04AtanDown ^ 2) 4 q11EdgeS000G015082F04AtanP4 q11EdgeS000G015082F04AtanP5 q11EdgeS000G015082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f0e775643ff623e4 : q11EdgeS000G015082F04AtanP6 = N3.frac (10722202606056702937066520590374854859264265911259801715847954042750969649544783860530302068291594881619010622961) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G015082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082F04AtanP6_exact : (q11EdgeS000G015082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G015082F04AtanP6 := by
  have hBridge1 : q11EdgeS000G015082F04AtanP6 = N3.frac (10722202606056702937066520590374854859264265911259801715847954042750969649544783860530302068291594881619010622961) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f0e775643ff623e4
  have hBridge2 : q11EdgeS000G015082F04AtanP5 = N3.frac (2283336966493360190145256191254471911528729936822526147592679820309149088902395983691922049449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a9fe8a3642b624b1
  have hBridge3 : q11EdgeS000G015082F04AtanDown = N3.frac (2166990467) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2166990467 : Int) * (2166990467 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4695847684068878089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G015082F04AtanDown * q11EdgeS000G015082F04AtanDown) = N3.frac (4695847684068878089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082F04AtanDown ^ 2) = (q11EdgeS000G015082F04AtanDown * q11EdgeS000G015082F04AtanDown) := pow_two q11EdgeS000G015082F04AtanDown
  have hBridge10 : (q11EdgeS000G015082F04AtanDown ^ 2) = N3.frac (4695847684068878089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2283336966493360190145256191254471911528729936822526147592679820309149088902395983691922049449 : Int) * (4695847684068878089 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (10722202606056702937066520590374854859264265911259801715847954042750969649544783860530302068291594881619010622961 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082F04AtanP5 * (q11EdgeS000G015082F04AtanDown ^ 2)) = N3.frac (10722202606056702937066520590374854859264265911259801715847954042750969649544783860530302068291594881619010622961) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10722202606056702937066520590374854859264265911259801715847954042750969649544783860530302068291594881619010622961 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (10722202606056702937066520590374854859264265911259801715847954042750969649544783860530302068291594881619010622961 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082F04AtanP5 * (q11EdgeS000G015082F04AtanDown ^ 2)) = q11EdgeS000G015082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082F04AtanDown ^ 2) 5 q11EdgeS000G015082F04AtanP5 q11EdgeS000G015082F04AtanP6 q11EdgeS000G015082F04AtanP5_exact hBridge19
def q11EdgeS000G015082F04AtanSeries : QI := ⟨((74394240359673607627471487845740266813276034263975697651124583311599541703057780676379692397469903511974867655561567524179529651134840057193661313291951253 : Rat) / (45045 * 2 ^ 507)), ((74394240376839032853177526671900313946521651400120301388518008833087010135412026724636823560735335365715509953727085945153123714915875456101624141055746923 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G015082F04AtanShifted : QI := ⟨((74394240359673607627471487845740266813276034263975697651124583311599541703057780676379692397469903511974867655561567524179529651134840057193661313291951253 : Rat) / (45045 * 2 ^ 507)), ((74394240376839032853177526671900313946521651400120301388518008833087010135412026724636823560735335365715509953727085945153123714915875456101624141055746923 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G015082F04AtanPositive : QI := ⟨((564044249955226841688389250125805086344206854828505433897168033014447459167881128093993736066725167742485634371252534387587361756773780949878524856406619674313749261038721 : Rat) / (859165191650390625 * 2 ^ 507)), ((564044249955554246193548131541803093963596996511474490869229506016661009251716923615554919102633991016364865998446186429721552814039208332805818352982429467581109899774847 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS000G015082F04AtanValue : QI := ⟨((1722774867689 : Rat) / 1099511627776), ((1722774867691 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_bef8c069afdd7289 : q11EdgeS000G015082F04AtanSeries.lo = N3.frac (74394240359673607627471487845740266813276034263975697651124583311599541703057780676379692397469903511974867655561567524179529651134840057193661313291951253) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G015082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a971503586863209 : q11EdgeS000G015082F04AtanSeries.hi = N3.frac (74394240376839032853177526671900313946521651400120301388518008833087010135412026724636823560735335365715509953727085945153123714915875456101624141055746923) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G015082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082F04AtanSeries_exact : atser q11EdgeS000G015082F04AtanRatio = q11EdgeS000G015082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G015082F04AtanRatio q11EdgeS000G015082F04AtanDown q11EdgeS000G015082F04AtanUp q11EdgeS000G015082F04AtanH0 q11EdgeS000G015082F04AtanP6 q11EdgeS000G015082F04AtanSeries
    q11EdgeS000G015082F04AtanDown_exact q11EdgeS000G015082F04AtanUp_exact q11EdgeS000G015082F04AtanH0_exact q11EdgeS000G015082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082F04AtanDown = N3.frac (2166990467) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G015082F04AtanUp = N3.frac (4333980935) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G015082F04AtanH0 = N3.frac (8737743640778091391075466372013124417842817985422157911852932754943782266402231116146909537731285226528670740282162715917) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6f9b50635cb6285c
  have hBridge7 : q11EdgeS000G015082F04AtanP6 = N3.frac (10722202606056702937066520590374854859264265911259801715847954042750969649544783860530302068291594881619010622961) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f0e775643ff623e4
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (2166990467 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2166990467 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G015082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (2166990467 : Int) * (8737743640778091391075466372013124417842817985422157911852932754943782266402231116146909537731285226528670740282162715917 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (18934607172655996506915304505731516212350311278825961165553931585955223292217289216221122739775071893545564996373279495534968163239 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G015082F04AtanDown * q11EdgeS000G015082F04AtanH0) = N3.frac (18934607172655996506915304505731516212350311278825961165553931585955223292217289216221122739775071893545564996373279495534968163239) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (2166990467 : Int) * (10722202606056702937066520590374854859264265911259801715847954042750969649544783860530302068291594881619010622961 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (23234910832567431726074051064201522436534290863453058278552759232095461685569877515344622146618269084694389545928218312787 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G015082F04AtanDown * q11EdgeS000G015082F04AtanP6) = N3.frac (23234910832567431726074051064201522436534290863453058278552759232095461685569877515344622146618269084694389545928218312787) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (23234910832567431726074051064201522436534290863453058278552759232095461685569877515344622146618269084694389545928218312787 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (23234910832567431726074051064201522436534290863453058278552759232095461685569877515344622146618269084694389545928218312787 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G015082F04AtanDown * q11EdgeS000G015082F04AtanP6) / (13 : Rat)) = N3.frac (23234910832567431726074051064201522436534290863453058278552759232095461685569877515344622146618269084694389545928218312787) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((18934607172655996506915304505731516212350311278825961165553931585955223292217289216221122739775071893545564996373279495534968163239 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (23234910832567431726074051064201522436534290863453058278552759232095461685569877515344622146618269084694389545928218312787 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (74394240359673607627471487845740266813276034263975697651124583311599541703057780676379692397469903511974867655561567524179529651134840057193661313291951253 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G015082F04AtanDown * q11EdgeS000G015082F04AtanH0) - ((q11EdgeS000G015082F04AtanDown * q11EdgeS000G015082F04AtanP6) / (13 : Rat))) = N3.frac (74394240359673607627471487845740266813276034263975697651124583311599541703057780676379692397469903511974867655561567524179529651134840057193661313291951253) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((18934607172655996506915304505731516212350311278825961165553931585955223292217289216221122739775071893545564996373279495534968163239 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (23234910832567431726074051064201522436534290863453058278552759232095461685569877515344622146618269084694389545928218312787 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (74394240359673607627471487845901284745345726565837390824999499862084724338741510370250063018948325061455866906742905755655594255891772176746943866199565163 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G015082F04AtanDown * q11EdgeS000G015082F04AtanH0) + ((q11EdgeS000G015082F04AtanDown * q11EdgeS000G015082F04AtanP6) / (13 : Rat))) = N3.frac (74394240359673607627471487845901284745345726565837390824999499862084724338741510370250063018948325061455866906742905755655594255891772176746943866199565163) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((4333980935 : Int) * 549755813888 - (2166990467 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G015082F04AtanUp - q11EdgeS000G015082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((74394240359673607627471487845901284745345726565837390824999499862084724338741510370250063018948325061455866906742905755655594255891772176746943866199565163 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (74394240376839032853177526671900313946521651400120301388518008833087010135412026724636823560735335365715509953727085945153123714915875456101624141055746923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G015082F04AtanDown * q11EdgeS000G015082F04AtanH0) + ((q11EdgeS000G015082F04AtanDown * q11EdgeS000G015082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G015082F04AtanUp - q11EdgeS000G015082F04AtanDown)) = N3.frac (74394240376839032853177526671900313946521651400120301388518008833087010135412026724636823560735335365715509953727085945153123714915875456101624141055746923) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G015082F04AtanSeries.lo = N3.frac (74394240359673607627471487845740266813276034263975697651124583311599541703057780676379692397469903511974867655561567524179529651134840057193661313291951253) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bef8c069afdd7289
  have hBridge52 : q11EdgeS000G015082F04AtanSeries.hi = N3.frac (74394240376839032853177526671900313946521651400120301388518008833087010135412026724636823560735335365715509953727085945153123714915875456101624141055746923) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a971503586863209
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (74394240359673607627471487845740266813276034263975697651124583311599541703057780676379692397469903511974867655561567524179529651134840057193661313291951253 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (74394240359673607627471487845740266813276034263975697651124583311599541703057780676379692397469903511974867655561567524179529651134840057193661313291951253 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G015082F04AtanDown * q11EdgeS000G015082F04AtanH0) - ((q11EdgeS000G015082F04AtanDown * q11EdgeS000G015082F04AtanP6) / (13 : Rat))) = q11EdgeS000G015082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (74394240376839032853177526671900313946521651400120301388518008833087010135412026724636823560735335365715509953727085945153123714915875456101624141055746923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (74394240376839032853177526671900313946521651400120301388518008833087010135412026724636823560735335365715509953727085945153123714915875456101624141055746923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G015082F04AtanDown * q11EdgeS000G015082F04AtanH0) + ((q11EdgeS000G015082F04AtanDown * q11EdgeS000G015082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G015082F04AtanUp - q11EdgeS000G015082F04AtanDown)) = q11EdgeS000G015082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_07418d19838405e2 : q11EdgeS000G015082F04AtanShifted.lo = N3.frac (74394240359673607627471487845740266813276034263975697651124583311599541703057780676379692397469903511974867655561567524179529651134840057193661313291951253) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G015082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1d628d4f7e8d0446 : q11EdgeS000G015082F04AtanShifted.hi = N3.frac (74394240376839032853177526671900313946521651400120301388518008833087010135412026724636823560735335365715509953727085945153123714915875456101624141055746923) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G015082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082F04AtanShifted_exact : atanS q11EdgeS000G015082F04AtanReduced = q11EdgeS000G015082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G015082F04AtanReduced q11EdgeS000G015082F04AtanRatio q11EdgeS000G015082F04AtanIndex q11EdgeS000G015082F04AtanSeries q11EdgeS000G015082F04AtanShifted
    q11EdgeS000G015082F04AtanIndex_exact q11EdgeS000G015082F04AtanRatio_exact q11EdgeS000G015082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082F04AtanSeries.lo = N3.frac (74394240359673607627471487845740266813276034263975697651124583311599541703057780676379692397469903511974867655561567524179529651134840057193661313291951253) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bef8c069afdd7289
  have hBridge5 : q11EdgeS000G015082F04AtanSeries.hi = N3.frac (74394240376839032853177526671900313946521651400120301388518008833087010135412026724636823560735335365715509953727085945153123714915875456101624141055746923) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a971503586863209
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (74394240359673607627471487845740266813276034263975697651124583311599541703057780676379692397469903511974867655561567524179529651134840057193661313291951253 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (74394240359673607627471487845740266813276034263975697651124583311599541703057780676379692397469903511974867655561567524179529651134840057193661313291951253 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G015082F04AtanSeries.lo) = N3.frac (74394240359673607627471487845740266813276034263975697651124583311599541703057780676379692397469903511974867655561567524179529651134840057193661313291951253) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (74394240376839032853177526671900313946521651400120301388518008833087010135412026724636823560735335365715509953727085945153123714915875456101624141055746923 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (74394240376839032853177526671900313946521651400120301388518008833087010135412026724636823560735335365715509953727085945153123714915875456101624141055746923 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G015082F04AtanSeries.hi) = N3.frac (74394240376839032853177526671900313946521651400120301388518008833087010135412026724636823560735335365715509953727085945153123714915875456101624141055746923) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G015082F04AtanShifted.lo = N3.frac (74394240359673607627471487845740266813276034263975697651124583311599541703057780676379692397469903511974867655561567524179529651134840057193661313291951253) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_07418d19838405e2
  have hBridge17 : q11EdgeS000G015082F04AtanShifted.hi = N3.frac (74394240376839032853177526671900313946521651400120301388518008833087010135412026724636823560735335365715509953727085945153123714915875456101624141055746923) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1d628d4f7e8d0446
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (74394240359673607627471487845740266813276034263975697651124583311599541703057780676379692397469903511974867655561567524179529651134840057193661313291951253 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (74394240359673607627471487845740266813276034263975697651124583311599541703057780676379692397469903511974867655561567524179529651134840057193661313291951253 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G015082F04AtanSeries.lo) = q11EdgeS000G015082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (74394240376839032853177526671900313946521651400120301388518008833087010135412026724636823560735335365715509953727085945153123714915875456101624141055746923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (74394240376839032853177526671900313946521651400120301388518008833087010135412026724636823560735335365715509953727085945153123714915875456101624141055746923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G015082F04AtanSeries.hi) = q11EdgeS000G015082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G015082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e22c01611e313fcb : q11EdgeS000G015082F04AtanPositive.lo = N3.frac (564044249955226841688389250125805086344206854828505433897168033014447459167881128093993736066725167742485634371252534387587361756773780949878524856406619674313749261038721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G015082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3818f574ed1702a2 : q11EdgeS000G015082F04AtanPositive.hi = N3.frac (564044249955554246193548131541803093963596996511474490869229506016661009251716923615554919102633991016364865998446186429721552814039208332805818352982429467581109899774847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G015082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082F04AtanPositive_exact : atanP q11EdgeS000G015082F04AtanMagnitude = q11EdgeS000G015082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G015082F04AtanMagnitude q11EdgeS000G015082F04AtanReduced q11EdgeS000G015082F04AtanShifted q11EdgeS000G015082F04AtanPositive
    q11EdgeS000G015082F04AtanReduced_exact q11EdgeS000G015082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082F04AtanMagnitude = N3.frac (34535074138607454015829) (136128030950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (136128030950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136128030949999999999 rfl
  have hInt7 : (1 : Int) * 136128030950000000000 < (34535074138607454015829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34398946107657454015828 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G015082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G015082F04AtanShifted.lo = N3.frac (74394240359673607627471487845740266813276034263975697651124583311599541703057780676379692397469903511974867655561567524179529651134840057193661313291951253) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_07418d19838405e2
  have hBridge24 : q11EdgeS000G015082F04AtanShifted.hi = N3.frac (74394240376839032853177526671900313946521651400120301388518008833087010135412026724636823560735335365715509953727085945153123714915875456101624141055746923) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1d628d4f7e8d0446
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (74394240376839032853177526671900313946521651400120301388518008833087010135412026724636823560735335365715509953727085945153123714915875456101624141055746923 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (564044249955226841688389250125805086344206854828505433897168033014447459167881128093993736066725167742485634371252534387587361756773780949878524856406619674313749261038721 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G015082F04AtanShifted.hi) = N3.frac (564044249955226841688389250125805086344206854828505433897168033014447459167881128093993736066725167742485634371252534387587361756773780949878524856406619674313749261038721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (74394240359673607627471487845740266813276034263975697651124583311599541703057780676379692397469903511974867655561567524179529651134840057193661313291951253 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (564044249955554246193548131541803093963596996511474490869229506016661009251716923615554919102633991016364865998446186429721552814039208332805818352982429467581109899774847 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G015082F04AtanShifted.lo) = N3.frac (564044249955554246193548131541803093963596996511474490869229506016661009251716923615554919102633991016364865998446186429721552814039208332805818352982429467581109899774847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G015082F04AtanPositive.lo = N3.frac (564044249955226841688389250125805086344206854828505433897168033014447459167881128093993736066725167742485634371252534387587361756773780949878524856406619674313749261038721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e22c01611e313fcb
  have hBridge46 : q11EdgeS000G015082F04AtanPositive.hi = N3.frac (564044249955554246193548131541803093963596996511474490869229506016661009251716923615554919102633991016364865998446186429721552814039208332805818352982429467581109899774847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3818f574ed1702a2
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (564044249955226841688389250125805086344206854828505433897168033014447459167881128093993736066725167742485634371252534387587361756773780949878524856406619674313749261038721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (564044249955226841688389250125805086344206854828505433897168033014447459167881128093993736066725167742485634371252534387587361756773780949878524856406619674313749261038721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G015082F04AtanShifted.hi) = q11EdgeS000G015082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (564044249955554246193548131541803093963596996511474490869229506016661009251716923615554919102633991016364865998446186429721552814039208332805818352982429467581109899774847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (564044249955554246193548131541803093963596996511474490869229506016661009251716923615554919102633991016364865998446186429721552814039208332805818352982429467581109899774847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G015082F04AtanShifted.lo) = q11EdgeS000G015082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G015082F04AtanValue_exact : atanI q11EdgeS000G015082F04AtanArgument = q11EdgeS000G015082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G015082F04AtanArgument q11EdgeS000G015082F04AtanMagnitude q11EdgeS000G015082F04AtanPositive q11EdgeS000G015082F04AtanValue
    q11EdgeS000G015082F04AtanMagnitude_exact q11EdgeS000G015082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082F04AtanArgument = N3.frac (34535074138607454015829) (136128030950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (136128030950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136128030949999999999 rfl
  have hInt7 : (0 : Int) * 136128030950000000000 ≤ (34535074138607454015829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34535074138607454015829 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G015082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G015082F04AtanPositive.lo = N3.frac (564044249955226841688389250125805086344206854828505433897168033014447459167881128093993736066725167742485634371252534387587361756773780949878524856406619674313749261038721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e22c01611e313fcb
  have hBridge10 : q11EdgeS000G015082F04AtanPositive.hi = N3.frac (564044249955554246193548131541803093963596996511474490869229506016661009251716923615554919102633991016364865998446186429721552814039208332805818352982429467581109899774847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3818f574ed1702a2
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1722774867689 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (564044249955226841688389250125805086344206854828505433897168033014447459167881128093993736066725167742485634371252534387587361756773780949878524856406619674313749261038721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 240187603806016329692132227504183247861469044000862623125999254294632836711027194311932193888083449181028771164292339128826925610109897882179551953644625742201263275114496 rfl
  have hInt13 : (564044249955226841688389250125805086344206854828505433897168033014447459167881128093993736066725167742485634371252534387587361756773780949878524856406619674313749261038721 : Int) * 1099511627776 < ((1722774867689 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 119797454623382377668082933368861683319191700540177058129554602335958830425321842125364928447903740171660903363358889871686236794942366595572360949830574257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS000G015082F04AtanPositive.lo) = N3.frac (1722774867689) 1099511627776 := root129_rdn_cert (1722774867689 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1722774867691 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (564044249955554246193548131541803093963596996511474490869229506016661009251716923615554919102633991016364865998446186429721552814039208332805818352982429467581109899774847 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 240187605785055117539242231799643658929384267450814876870543501506037969382305422463022808935763688284172640257752056527206256295769777682594947030927167210190240871350271 rfl
  have hInt17 : (564044249955554246193548131541803093963596996511474490869229506016661009251716923615554919102633991016364865998446186429721552814039208332805818352982429467581109899774847 : Int) * 1099511627776 ≤ (1722774867691 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 119797452644343589820972929073401272251276477090224804385010355124553697754043613974274313400223501068517034269899172473306906109282486795156965872548032789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS000G015082F04AtanPositive.hi) = N3.frac (1722774867691) 1099511627776 := root129_rup_cert (1722774867691 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G015082F04AtanValue.lo = N3.frac (1722774867689) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G015082F04AtanValue.hi = N3.frac (1722774867691) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1722774867689 : Int) * 1099511627776 = (1722774867689 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G015082F04AtanPositive.lo) = q11EdgeS000G015082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1722774867691 : Int) * 1099511627776 = (1722774867691 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G015082F04AtanPositive.hi) = q11EdgeS000G015082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G015082F04 : EV := ⟨⟨((3563445948081 : Rat) / 549755813888), ((111357685881 : Rat) / 17179869184)⟩, ⟨((2124700633707 : Rat) / 1099511627776), ((2124700633739 : Rat) / 1099511627776)⟩, ⟨((1722774867689 : Rat) / 1099511627776), ((1722774867691 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G015082F04AtU_exact : edge q11EdgeS000G015082F04U q11EdgeS000G015082Y = q11EdgeS000G015082F04 := by
  refine q11Edge082_exact q11EdgeS000G015082F04U q11EdgeS000G015082Y q11EdgeS000G015082F04LogArgument q11EdgeS000G015082F04AtanArgument q11EdgeS000G015082F04LogValue q11EdgeS000G015082F04AtanValue q11EdgeS000G015082F04
    q11EdgeS000G015082F04LogArgument_exact q11EdgeS000G015082F04AtanArgument_exact q11EdgeS000G015082F04LogValue_exact q11EdgeS000G015082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082F04U = N3.frac (34535074138607454015829) (5000706731023829605000) := rfl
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
  have hInt18 : (0 : Int) * 5000706731023829605000 ≤ (34535074138607454015829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34535074138607454015829 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G015082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000141346204765921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000141346204765920 rfl
  have hInt22 : (0 : Int) * 1000141346204765921 ≤ (27225606190000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27225606190000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G015082F04LogValue.lo = N3.frac (2124700633707) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G015082F04LogValue.hi = N3.frac (2124700633739) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2124700633707 : Int) * (1099511627776 : Int) = (2124700633707 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082F04LogValue.lo) = N3.frac (2124700633707) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2124700633739 : Int) * (1099511627776 : Int) = (2124700633739 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082F04LogValue.hi) = N3.frac (2124700633739) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G015082F04AtanValue.lo = N3.frac (1722774867689) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G015082F04AtanValue.hi = N3.frac (1722774867691) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2124700633707 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1025189005931 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082F04LogValue.lo) - (1 : Rat)) = N3.frac (1025189005931) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5498335197858410688038809108480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34535074138607454015829 : Int) * (1025189005931 : Int) * (5498335197858410688038809108480000 : Int) = (35404978325912361891114526448881799 : Int) * 5000706731023829605000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G015082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082F04LogValue.lo) - (1 : Rat))) = N3.frac (35404978325912361891114526448881799) (5498335197858410688038809108480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000141346204765921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8591148746653766700060639232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (27225606190000000 : Int) * (1722774867689 : Int) * (8591148746653766700060639232 : Int) = (366434297669766167147734375 : Int) * 1000141346204765921 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G015082Y * q11EdgeS000G015082F04AtanValue.lo) = N3.frac (366434297669766167147734375) (8591148746653766700060639232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5498335197858410688038809108480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8591148746653766700060639232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5498335197858410688038809108480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((35404978325912361891114526448881799 : Int) * 8591148746653766700060639232 + (366434297669766167147734375 : Int) * 5498335197858410688038809108480000) * (5498335197858410688038809108480000 : Int) = (35639496276421012238089076448881799 : Int) * 5498335197858410688038809108480000 * 8591148746653766700060639232 := rfl
  have hBridge57 : ((q11EdgeS000G015082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082F04AtanValue.lo)) = N3.frac (35639496276421012238089076448881799) (5498335197858410688038809108480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2124700633739 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1025189005963 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082F04LogValue.hi) - (1 : Rat)) = N3.frac (1025189005963) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5498335197858410688038809108480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (34535074138607454015829 : Int) * (1025189005963 : Int) * (5498335197858410688038809108480000 : Int) = (35404978327017484263549964977388327 : Int) * 5000706731023829605000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G015082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082F04LogValue.hi) - (1 : Rat))) = N3.frac (35404978327017484263549964977388327) (5498335197858410688038809108480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000141346204765921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8591148746653766700060639232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (27225606190000000 : Int) * (1722774867691 : Int) * (8591148746653766700060639232 : Int) = (366434297670191567244453125 : Int) * 1000141346204765921 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G015082Y * q11EdgeS000G015082F04AtanValue.hi) = N3.frac (366434297670191567244453125) (8591148746653766700060639232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5498335197858410688038809108480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8591148746653766700060639232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (189597765443393472001338245120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((35404978327017484263549964977388327 : Int) * 8591148746653766700060639232 + (366434297670191567244453125 : Int) * 5498335197858410688038809108480000) * (189597765443393472001338245120000 : Int) = (1228948147500910581606428102668563 : Int) * 5498335197858410688038809108480000 * 8591148746653766700060639232 := rfl
  have hBridge77 : ((q11EdgeS000G015082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082F04AtanValue.hi)) = N3.frac (1228948147500910581606428102668563) (189597765443393472001338245120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5498335197858410688038809108480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7126891896162 : Int) * 5498335197858410688038809108480000 ≤ (35639496276421012238089076448881799 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4964023314302013815148519855489024 rfl
  have hInt80 : (35639496276421012238089076448881799 : Int) * 1099511627776 < ((7126891896162 : Int)+1) * 5498335197858410688038809108480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 534311883556396872890289252990975 rfl
  have hBridge81 : (rdn ((q11EdgeS000G015082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082F04AtanValue.lo))) = N3.frac (7126891896162) 1099511627776 := root129_rdn_cert (7126891896162 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (189597765443393472001338245120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7126891896384 : Int)-1) * 189597765443393472001338245120000 < (1228948147500910581606428102668563 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 180213513846508073120858151845887 rfl
  have hInt84 : (1228948147500910581606428102668563 : Int) * 1099511627776 ≤ (7126891896384 : Int) * 189597765443393472001338245120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9384251596885398880480093274112 rfl
  have hBridge85 : (rup ((q11EdgeS000G015082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082F04AtanValue.hi))) = N3.frac (7126891896384) 1099511627776 := root129_rup_cert (7126891896384 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G015082F04.g.lo = N3.frac (3563445948081) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7126891896162 : Int) * 549755813888 = (3563445948081 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G015082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082F04AtanValue.lo))) = q11EdgeS000G015082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G015082F04.g.hi = N3.frac (111357685881) (17179869184) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7126891896384 : Int) * 17179869184 = (111357685881 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G015082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082F04AtanValue.hi))) = q11EdgeS000G015082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G015082F04.l.lo = N3.frac (2124700633707) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2124700633707 : Int) * 1099511627776 = (2124700633707 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082F04LogValue.lo) = q11EdgeS000G015082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G015082F04.l.hi = N3.frac (2124700633739) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2124700633739 : Int) * 1099511627776 = (2124700633739 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082F04LogValue.hi) = q11EdgeS000G015082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G015082F04.a.lo = N3.frac (1722774867689) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1722774867689 : Int) * 1099511627776 = (1722774867689 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G015082F04AtanValue.lo = q11EdgeS000G015082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G015082F04.a.hi = N3.frac (1722774867691) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1722774867691 : Int) * 1099511627776 = (1722774867691 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G015082F04AtanValue.hi = q11EdgeS000G015082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G015082F04_exact : edge (q11EdgeS000G015082X + frequencyEdge 4) q11EdgeS000G015082Y = q11EdgeS000G015082F04 := by
  rw [q11EdgeS000G015082F04U_exact]
  exact q11EdgeS000G015082F04AtU_exact

end Li2Lean.P0.Q11Data
end
