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
def q11EdgeS000G015082P00U : Rat := ((10781717166244263392079 : Rat) / 5000706731023829605000)
def q11EdgeS000G015082P00LogArgument : Rat := ((116263955893696553328769250060937939279942241 : Rat) / 25007067809707036093241710360074456025000000)
def q11EdgeS000G015082P00AtanArgument : Rat := ((10781717166244263392079 : Rat) / 136128030950000000000)
theorem q11EdgeS000G015082P00U_exact : q11EdgeS000G015082X - pinnedEdge 0 = q11EdgeS000G015082P00U := by
  have hBridge1 : q11EdgeS000G015082X = N3.frac (12031893849000220793329) (5000706731023829605000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031893849000220793329 : Int) * 32 - (8 : Int) * 5000706731023829605000) * (5000706731023829605000 : Int) = (10781717166244263392079 : Int) * 5000706731023829605000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G015082X - pinnedEdge 0) = N3.frac (10781717166244263392079) (5000706731023829605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G015082P00U = N3.frac (10781717166244263392079) (5000706731023829605000) := rfl
  have hInt9 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10781717166244263392079 : Int) * 5000706731023829605000 = (10781717166244263392079 : Int) * 5000706731023829605000 := rfl
  have hBridge12 : (q11EdgeS000G015082X - pinnedEdge 0) = q11EdgeS000G015082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G015082P00LogArgument_exact : q11EdgeS000G015082P00U ^ 2 + q11EdgeS000G015082Y ^ 2 = q11EdgeS000G015082P00LogArgument := by
  have hBridge1 : q11EdgeS000G015082P00U = N3.frac (10781717166244263392079) (5000706731023829605000) := rfl
  have hInt2 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10781717166244263392079 : Int) * (10781717166244263392079 : Int) * (25007067809707036093241710360074456025000000 : Int) = (116245425052886229170866750060937939279942241 : Int) * 5000706731023829605000 * 5000706731023829605000 := rfl
  have hBridge6 : (q11EdgeS000G015082P00U * q11EdgeS000G015082P00U) = N3.frac (116245425052886229170866750060937939279942241) (25007067809707036093241710360074456025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P00U ^ 2) = (q11EdgeS000G015082P00U * q11EdgeS000G015082P00U) := pow_two q11EdgeS000G015082P00U
  have hBridge8 : (q11EdgeS000G015082P00U ^ 2) = N3.frac (116245425052886229170866750060937939279942241) (25007067809707036093241710360074456025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((116245425052886229170866750060937939279942241 : Int) * 1000282712388281443729668414402978241 + (741233632412966316100000000000000 : Int) * 25007067809707036093241710360074456025000000) * (25007067809707036093241710360074456025000000 : Int) = (116263955893696553328769250060937939279942241 : Int) * 25007067809707036093241710360074456025000000 * 1000282712388281443729668414402978241 := rfl
  have hBridge21 : ((q11EdgeS000G015082P00U ^ 2) + (q11EdgeS000G015082Y ^ 2)) = N3.frac (116263955893696553328769250060937939279942241) (25007067809707036093241710360074456025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G015082P00LogArgument = N3.frac (116263955893696553328769250060937939279942241) (25007067809707036093241710360074456025000000) := rfl
  have hInt23 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (116263955893696553328769250060937939279942241 : Int) * 25007067809707036093241710360074456025000000 = (116263955893696553328769250060937939279942241 : Int) * 25007067809707036093241710360074456025000000 := rfl
  have hBridge26 : ((q11EdgeS000G015082P00U ^ 2) + (q11EdgeS000G015082Y ^ 2)) = q11EdgeS000G015082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G015082P00AtanArgument_exact : q11EdgeS000G015082P00U / q11EdgeS000G015082Y = q11EdgeS000G015082P00AtanArgument := by
  have hBridge1 : q11EdgeS000G015082P00U = N3.frac (10781717166244263392079) (5000706731023829605000) := rfl
  have hBridge2 : q11EdgeS000G015082Y = N3.frac (27225606190000000) (1000141346204765921) := rfl
  have hInt3 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000141346204765921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (136128030950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (27225606190000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10781717166244263392079 : Int) * 1000141346204765921 * (136128030950000000000 : Int) = (10781717166244263392079 : Int) * 5000706731023829605000 * (27225606190000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G015082P00U / q11EdgeS000G015082Y) = N3.frac (10781717166244263392079) (136128030950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G015082P00AtanArgument = N3.frac (10781717166244263392079) (136128030950000000000) := rfl
  have hInt10 : (136128030950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (136128030950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10781717166244263392079 : Int) * 136128030950000000000 = (10781717166244263392079 : Int) * 136128030950000000000 := rfl
  have hBridge13 : (q11EdgeS000G015082P00U / q11EdgeS000G015082Y) = q11EdgeS000G015082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G015082P00LogK : Int := 2
def q11EdgeS000G015082P00LogDown : Rat := ((319493603691 : Rat) / 274877906944)
def q11EdgeS000G015082P00LogUp : Rat := ((1277974414765 : Rat) / 1099511627776)
def q11EdgeS000G015082P00LogY : Rat := ((44615696747 : Rat) / 594371510635)
theorem q11EdgeS000G015082P00LogK_exact : logRed q11EdgeS000G015082P00LogArgument = q11EdgeS000G015082P00LogK := by
  have hBridge1 : q11EdgeS000G015082P00LogArgument = N3.frac (116263955893696553328769250060937939279942241) (25007067809707036093241710360074456025000000) := rfl
  have hInt2 : (25007067809707036093241710360074456025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (11922931994571061304954076693516076558211361 : Int) * 116263955893696553328769250060937939279942241 + (-55432618093764152565053450076041581094874014 : Int) * 25007067809707036093241710360074456025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G015082P00LogArgument.num = (116263955893696553328769250060937939279942241 : Int) ∧ q11EdgeS000G015082P00LogArgument.den = (25007067809707036093241710360074456025000000 : Nat) := N3.canonical hInt2 (11922931994571061304954076693516076558211361) (-55432618093764152565053450076041581094874014) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 116263955893696553328769250060937939279942241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (116263955893696553328769250060937939279942241 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 116263955893696553328769250060937939279942241 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25007067809707036093241710360074456025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25007067809707036093241710360074456025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25007067809707036093241710360074456025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (100028271238828144372966841440297824100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (116263955893696553328769250060937939279942241 : Int) * 1 * (100028271238828144372966841440297824100000000 : Int) = (116263955893696553328769250060937939279942241 : Int) * 25007067809707036093241710360074456025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G015082P00LogArgument / pow2z (2 : Int)) = N3.frac (116263955893696553328769250060937939279942241) (100028271238828144372966841440297824100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (100028271238828144372966841440297824100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100028271238828144372966841440297824099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (116263955893696553328769250060937939279942241 : Int) * 3 ≤ (4 : Int) * 100028271238828144372966841440297824100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51321217274222917505559615578377478560173277 rfl
  have hBridge42 : (q11EdgeS000G015082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (100028271238828144372966841440297824100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100028271238828144372966841440297824099999999 rfl
  have hInt45 : (2 : Int) * 100028271238828144372966841440297824100000000 ≤ (116263955893696553328769250060937939279942241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148735325203433371240374067302218169639826723 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G015082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G015082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G015082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 116263955893696553328769250060937939279942241 : Int) - (Nat.log2 25007067809707036093241710360074456025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G015082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G015082P00LogDown_exact : rdn (q11EdgeS000G015082P00LogArgument / pow2z q11EdgeS000G015082P00LogK) = q11EdgeS000G015082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G015082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G015082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G015082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P00LogArgument = N3.frac (116263955893696553328769250060937939279942241) (25007067809707036093241710360074456025000000) := rfl
  have hInt10 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100028271238828144372966841440297824100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116263955893696553328769250060937939279942241 : Int) * 1 * (100028271238828144372966841440297824100000000 : Int) = (116263955893696553328769250060937939279942241 : Int) * 25007067809707036093241710360074456025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082P00LogArgument / pow2z q11EdgeS000G015082P00LogK) = N3.frac (116263955893696553328769250060937939279942241) (100028271238828144372966841440297824100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100028271238828144372966841440297824100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1277974414764 : Int) * 100028271238828144372966841440297824100000000 ≤ (116263955893696553328769250060937939279942241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59315090101470493154466210944227736771286016 rfl
  have hInt18 : (116263955893696553328769250060937939279942241 : Int) * 1099511627776 < ((1277974414764 : Int)+1) * 100028271238828144372966841440297824100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40713181137357651218500630496070087328713983 rfl
  have hBridge19 : (rdn (q11EdgeS000G015082P00LogArgument / pow2z q11EdgeS000G015082P00LogK)) = N3.frac (1277974414764) 1099511627776 := root129_rdn_cert (1277974414764 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G015082P00LogDown = N3.frac (319493603691) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1277974414764 : Int) * 274877906944 = (319493603691 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G015082P00LogArgument / pow2z q11EdgeS000G015082P00LogK)) = q11EdgeS000G015082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G015082P00LogUp_exact : rup (q11EdgeS000G015082P00LogArgument / pow2z q11EdgeS000G015082P00LogK) = q11EdgeS000G015082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G015082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G015082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G015082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P00LogArgument = N3.frac (116263955893696553328769250060937939279942241) (25007067809707036093241710360074456025000000) := rfl
  have hInt10 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100028271238828144372966841440297824100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116263955893696553328769250060937939279942241 : Int) * 1 * (100028271238828144372966841440297824100000000 : Int) = (116263955893696553328769250060937939279942241 : Int) * 25007067809707036093241710360074456025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082P00LogArgument / pow2z q11EdgeS000G015082P00LogK) = N3.frac (116263955893696553328769250060937939279942241) (100028271238828144372966841440297824100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100028271238828144372966841440297824100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1277974414765 : Int)-1) * 100028271238828144372966841440297824100000000 < (116263955893696553328769250060937939279942241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59315090101470493154466210944227736771286015 rfl
  have hInt18 : (116263955893696553328769250060937939279942241 : Int) * 1099511627776 ≤ (1277974414765 : Int) * 100028271238828144372966841440297824100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40713181137357651218500630496070087328713984 rfl
  have hBridge19 : (rup (q11EdgeS000G015082P00LogArgument / pow2z q11EdgeS000G015082P00LogK)) = N3.frac (1277974414765) 1099511627776 := root129_rup_cert (1277974414765 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G015082P00LogUp = N3.frac (1277974414765) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1277974414765 : Int) * 1099511627776 = (1277974414765 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G015082P00LogArgument / pow2z q11EdgeS000G015082P00LogK)) = q11EdgeS000G015082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G015082P00LogY_exact : logCoordinate q11EdgeS000G015082P00LogDown = q11EdgeS000G015082P00LogY := by
  have hBridge1 : q11EdgeS000G015082P00LogDown = N3.frac (319493603691) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((319493603691 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (44615696747 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS000G015082P00LogDown - (1 : Rat)) = N3.frac (44615696747) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((319493603691 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (594371510635 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS000G015082P00LogDown + (1 : Rat)) = N3.frac (594371510635) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (594371510635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (594371510635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44615696747 : Int) * 274877906944 * (594371510635 : Int) = (44615696747 : Int) * 274877906944 * (594371510635 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G015082P00LogDown - (1 : Rat)) / (q11EdgeS000G015082P00LogDown + (1 : Rat))) = N3.frac (44615696747) (594371510635) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G015082P00LogDown = ((q11EdgeS000G015082P00LogDown - (1 : Rat)) / (q11EdgeS000G015082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G015082P00LogDown = N3.frac (44615696747) (594371510635) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G015082P00LogY = N3.frac (44615696747) (594371510635) := rfl
  have hInt23 : (594371510635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (594371510635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44615696747 : Int) * 594371510635 = (44615696747 : Int) * 594371510635 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G015082P00LogDown = q11EdgeS000G015082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G015082P00LogH0 : Rat := ((545798986522261598858006631681707883281715928623920872871895787796103578778793421553142339890729644205795628671138502916 : Rat) / 544772330761703746316215133903946075859672288309887024766815920521633542581524650759851898182855012915305223566904296875)
def q11EdgeS000G015082P00LogH1 : Rat := ((515762175569902915621769767625990579916614955058565101695500128302853681618061244402616844076449 : Rat) / 1542052188686794032832897254449713281956246451813065376525550408336144959712674139604070788671875)
def q11EdgeS000G015082P00LogH2 : Rat := ((876526702874531609319177200303802873537355976284227425025398764695381536 : Rat) / 4364988488510243797104941184751570204952234257420638491241666147972046875)
def q11EdgeS000G015082P00LogH3 : Rat := ((1772870182278230254394602768109071593606147077129 : Rat) / 12355693694811012481781222721889397009693784661875)
def q11EdgeS000G015082P00LogH4 : Rat := ((3903967462765833496573556 : Rat) / 34974471772798659892219275)
def q11EdgeS000G015082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G015082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G015082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G015082P00LogP1 : Rat := ((1990560396220266382009 : Rat) / 353277492654531918103225)
def q11EdgeS000G015082P00LogP2 : Rat := ((3962330691000583889243161910171334718876081 : Rat) / 124804986816272853351325482039286838481755400625)
def q11EdgeS000G015082P00LogP3 : Rat := ((7887258550233844148433008061592853713051357826117439480678826729 : Rat) / 44090792813234785829342840250015860656083174317380186780218849979515625)
def q11EdgeS000G015082P00LogP4 : Rat := ((15700064504845164605536650738034777530261369319677453927129815404441765706927833918561 : Rat) / 15576284734210040735685830853027406888446933856697630065914650589253989492047213531354250390625)
def q11EdgeS000G015082P00LogP5 : Rat := ((31251926621448331181672385744015820730323353389887283613642787002250174473329911828949658113856664621569049 : Rat) / 5502750815774785316325405392969152281410831195049363886533494146683167096783077280402544426089444574902072965322265625)
def q11EdgeS000G015082P00LogP6 : Rat := ((62208847438236881018246106957790682840995257986547038793207914627636728276605737602008502460384848675686374824588527568004839441 : Rat) / 1943998010899596239683022215202473069608229595497549922348450685578582272826173441126080771116992714652496528338484368170408989482109619140625)
theorem q11EdgeS000G015082P00LogH6_exact : hsum (q11EdgeS000G015082P00LogY ^ 2) 6 0 = q11EdgeS000G015082P00LogH6 := by
  have hBridge1 : q11EdgeS000G015082P00LogY = N3.frac (44615696747) (594371510635) := rfl
  have hInt2 : (594371510635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (594371510635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (353277492654531918103225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44615696747 : Int) * (44615696747 : Int) * (353277492654531918103225 : Int) = (1990560396220266382009 : Int) * 594371510635 * 594371510635 := rfl
  have hBridge6 : (q11EdgeS000G015082P00LogY * q11EdgeS000G015082P00LogY) = N3.frac (1990560396220266382009) (353277492654531918103225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P00LogY ^ 2) = (q11EdgeS000G015082P00LogY * q11EdgeS000G015082P00LogY) := pow_two q11EdgeS000G015082P00LogY
  have hBridge8 : (q11EdgeS000G015082P00LogY ^ 2) = N3.frac (1990560396220266382009) (353277492654531918103225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G015082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G015082P00LogH5_exact : hsum (q11EdgeS000G015082P00LogY ^ 2) 5 1 = q11EdgeS000G015082P00LogH5 := by
  have hBridge1 : q11EdgeS000G015082P00LogY = N3.frac (44615696747) (594371510635) := rfl
  have hInt2 : (594371510635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (594371510635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (353277492654531918103225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44615696747 : Int) * (44615696747 : Int) * (353277492654531918103225 : Int) = (1990560396220266382009 : Int) * 594371510635 * 594371510635 := rfl
  have hBridge6 : (q11EdgeS000G015082P00LogY * q11EdgeS000G015082P00LogY) = N3.frac (1990560396220266382009) (353277492654531918103225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P00LogY ^ 2) = (q11EdgeS000G015082P00LogY * q11EdgeS000G015082P00LogY) := pow_two q11EdgeS000G015082P00LogY
  have hBridge8 : (q11EdgeS000G015082P00LogY ^ 2) = N3.frac (1990560396220266382009) (353277492654531918103225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (353277492654531918103225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1990560396220266382009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 353277492654531918103225 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G015082P00LogY ^ 2) * q11EdgeS000G015082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G015082P00LogY ^ 2) * q11EdgeS000G015082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G015082P00LogY ^ 2) * q11EdgeS000G015082P00LogH6)) = q11EdgeS000G015082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082P00LogY ^ 2) 5 0 q11EdgeS000G015082P00LogH6 q11EdgeS000G015082P00LogH5 q11EdgeS000G015082P00LogH6_exact hBridge32
theorem q11EdgeS000G015082P00LogH4_exact : hsum (q11EdgeS000G015082P00LogY ^ 2) 4 2 = q11EdgeS000G015082P00LogH4 := by
  have hBridge1 : q11EdgeS000G015082P00LogY = N3.frac (44615696747) (594371510635) := rfl
  have hInt2 : (594371510635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (594371510635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (353277492654531918103225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44615696747 : Int) * (44615696747 : Int) * (353277492654531918103225 : Int) = (1990560396220266382009 : Int) * 594371510635 * 594371510635 := rfl
  have hBridge6 : (q11EdgeS000G015082P00LogY * q11EdgeS000G015082P00LogY) = N3.frac (1990560396220266382009) (353277492654531918103225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P00LogY ^ 2) = (q11EdgeS000G015082P00LogY * q11EdgeS000G015082P00LogY) := pow_two q11EdgeS000G015082P00LogY
  have hBridge8 : (q11EdgeS000G015082P00LogY ^ 2) = N3.frac (1990560396220266382009) (353277492654531918103225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P00LogH4 = N3.frac (3903967462765833496573556) (34974471772798659892219275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (353277492654531918103225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3886052419199851099135475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1990560396220266382009 : Int) * (1 : Int) * (3886052419199851099135475 : Int) = (1990560396220266382009 : Int) * 353277492654531918103225 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G015082P00LogY ^ 2) * q11EdgeS000G015082P00LogH5) = N3.frac (1990560396220266382009) (3886052419199851099135475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3886052419199851099135475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34974471772798659892219275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3886052419199851099135475 + (1990560396220266382009 : Int) * 9) * (34974471772798659892219275 : Int) = (3903967462765833496573556 : Int) * 9 * 3886052419199851099135475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G015082P00LogY ^ 2) * q11EdgeS000G015082P00LogH5)) = N3.frac (3903967462765833496573556) (34974471772798659892219275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (34974471772798659892219275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34974471772798659892219275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3903967462765833496573556 : Int) * 34974471772798659892219275 = (3903967462765833496573556 : Int) * 34974471772798659892219275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G015082P00LogY ^ 2) * q11EdgeS000G015082P00LogH5)) = q11EdgeS000G015082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082P00LogY ^ 2) 4 1 q11EdgeS000G015082P00LogH5 q11EdgeS000G015082P00LogH4 q11EdgeS000G015082P00LogH5_exact hBridge32
theorem q11EdgeS000G015082P00LogH3_exact : hsum (q11EdgeS000G015082P00LogY ^ 2) 3 3 = q11EdgeS000G015082P00LogH3 := by
  have hBridge1 : q11EdgeS000G015082P00LogY = N3.frac (44615696747) (594371510635) := rfl
  have hInt2 : (594371510635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (594371510635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (353277492654531918103225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44615696747 : Int) * (44615696747 : Int) * (353277492654531918103225 : Int) = (1990560396220266382009 : Int) * 594371510635 * 594371510635 := rfl
  have hBridge6 : (q11EdgeS000G015082P00LogY * q11EdgeS000G015082P00LogY) = N3.frac (1990560396220266382009) (353277492654531918103225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P00LogY ^ 2) = (q11EdgeS000G015082P00LogY * q11EdgeS000G015082P00LogY) := pow_two q11EdgeS000G015082P00LogY
  have hBridge8 : (q11EdgeS000G015082P00LogY ^ 2) = N3.frac (1990560396220266382009) (353277492654531918103225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P00LogH3 = N3.frac (1772870182278230254394602768109071593606147077129) (12355693694811012481781222721889397009693784661875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082P00LogH4 = N3.frac (3903967462765833496573556) (34974471772798659892219275) := rfl
  have hInt19 : (353277492654531918103225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (34974471772798659892219275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12355693694811012481781222721889397009693784661875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1990560396220266382009 : Int) * (3903967462765833496573556 : Int) * (12355693694811012481781222721889397009693784661875 : Int) = (7771083019514185568713807839157735078463554004 : Int) * 353277492654531918103225 * 34974471772798659892219275 := rfl
  have hBridge23 : ((q11EdgeS000G015082P00LogY ^ 2) * q11EdgeS000G015082P00LogH4) = N3.frac (7771083019514185568713807839157735078463554004) (12355693694811012481781222721889397009693784661875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12355693694811012481781222721889397009693784661875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12355693694811012481781222721889397009693784661875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12355693694811012481781222721889397009693784661875 + (7771083019514185568713807839157735078463554004 : Int) * 7) * (12355693694811012481781222721889397009693784661875 : Int) = (1772870182278230254394602768109071593606147077129 : Int) * 7 * 12355693694811012481781222721889397009693784661875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G015082P00LogY ^ 2) * q11EdgeS000G015082P00LogH4)) = N3.frac (1772870182278230254394602768109071593606147077129) (12355693694811012481781222721889397009693784661875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12355693694811012481781222721889397009693784661875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12355693694811012481781222721889397009693784661875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1772870182278230254394602768109071593606147077129 : Int) * 12355693694811012481781222721889397009693784661875 = (1772870182278230254394602768109071593606147077129 : Int) * 12355693694811012481781222721889397009693784661875 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G015082P00LogY ^ 2) * q11EdgeS000G015082P00LogH4)) = q11EdgeS000G015082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082P00LogY ^ 2) 3 2 q11EdgeS000G015082P00LogH4 q11EdgeS000G015082P00LogH3 q11EdgeS000G015082P00LogH4_exact hBridge32
theorem q11EdgeS000G015082P00LogH2_exact : hsum (q11EdgeS000G015082P00LogY ^ 2) 2 4 = q11EdgeS000G015082P00LogH2 := by
  have hBridge1 : q11EdgeS000G015082P00LogY = N3.frac (44615696747) (594371510635) := rfl
  have hInt2 : (594371510635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (594371510635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (353277492654531918103225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44615696747 : Int) * (44615696747 : Int) * (353277492654531918103225 : Int) = (1990560396220266382009 : Int) * 594371510635 * 594371510635 := rfl
  have hBridge6 : (q11EdgeS000G015082P00LogY * q11EdgeS000G015082P00LogY) = N3.frac (1990560396220266382009) (353277492654531918103225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P00LogY ^ 2) = (q11EdgeS000G015082P00LogY * q11EdgeS000G015082P00LogY) := pow_two q11EdgeS000G015082P00LogY
  have hBridge8 : (q11EdgeS000G015082P00LogY ^ 2) = N3.frac (1990560396220266382009) (353277492654531918103225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P00LogH2 = N3.frac (876526702874531609319177200303802873537355976284227425025398764695381536) (4364988488510243797104941184751570204952234257420638491241666147972046875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082P00LogH3 = N3.frac (1772870182278230254394602768109071593606147077129) (12355693694811012481781222721889397009693784661875) := rfl
  have hInt19 : (353277492654531918103225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12355693694811012481781222721889397009693784661875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4364988488510243797104941184751570204952234257420638491241666147972046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1990560396220266382009 : Int) * (1772870182278230254394602768109071593606147077129 : Int) * (4364988488510243797104941184751570204952234257420638491241666147972046875 : Int) = (3529005172482849898188963353488832546909124800099726777065535100972161 : Int) * 353277492654531918103225 * 12355693694811012481781222721889397009693784661875 := rfl
  have hBridge23 : ((q11EdgeS000G015082P00LogY ^ 2) * q11EdgeS000G015082P00LogH3) = N3.frac (3529005172482849898188963353488832546909124800099726777065535100972161) (4364988488510243797104941184751570204952234257420638491241666147972046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4364988488510243797104941184751570204952234257420638491241666147972046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4364988488510243797104941184751570204952234257420638491241666147972046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4364988488510243797104941184751570204952234257420638491241666147972046875 + (3529005172482849898188963353488832546909124800099726777065535100972161 : Int) * 5) * (4364988488510243797104941184751570204952234257420638491241666147972046875 : Int) = (876526702874531609319177200303802873537355976284227425025398764695381536 : Int) * 5 * 4364988488510243797104941184751570204952234257420638491241666147972046875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G015082P00LogY ^ 2) * q11EdgeS000G015082P00LogH3)) = N3.frac (876526702874531609319177200303802873537355976284227425025398764695381536) (4364988488510243797104941184751570204952234257420638491241666147972046875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4364988488510243797104941184751570204952234257420638491241666147972046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4364988488510243797104941184751570204952234257420638491241666147972046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (876526702874531609319177200303802873537355976284227425025398764695381536 : Int) * 4364988488510243797104941184751570204952234257420638491241666147972046875 = (876526702874531609319177200303802873537355976284227425025398764695381536 : Int) * 4364988488510243797104941184751570204952234257420638491241666147972046875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G015082P00LogY ^ 2) * q11EdgeS000G015082P00LogH3)) = q11EdgeS000G015082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082P00LogY ^ 2) 2 3 q11EdgeS000G015082P00LogH3 q11EdgeS000G015082P00LogH2 q11EdgeS000G015082P00LogH3_exact hBridge32
theorem q11EdgeS000G015082P00LogH1_exact : hsum (q11EdgeS000G015082P00LogY ^ 2) 1 5 = q11EdgeS000G015082P00LogH1 := by
  have hBridge1 : q11EdgeS000G015082P00LogY = N3.frac (44615696747) (594371510635) := rfl
  have hInt2 : (594371510635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (594371510635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (353277492654531918103225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44615696747 : Int) * (44615696747 : Int) * (353277492654531918103225 : Int) = (1990560396220266382009 : Int) * 594371510635 * 594371510635 := rfl
  have hBridge6 : (q11EdgeS000G015082P00LogY * q11EdgeS000G015082P00LogY) = N3.frac (1990560396220266382009) (353277492654531918103225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P00LogY ^ 2) = (q11EdgeS000G015082P00LogY * q11EdgeS000G015082P00LogY) := pow_two q11EdgeS000G015082P00LogY
  have hBridge8 : (q11EdgeS000G015082P00LogY ^ 2) = N3.frac (1990560396220266382009) (353277492654531918103225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P00LogH1 = N3.frac (515762175569902915621769767625990579916614955058565101695500128302853681618061244402616844076449) (1542052188686794032832897254449713281956246451813065376525550408336144959712674139604070788671875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082P00LogH2 = N3.frac (876526702874531609319177200303802873537355976284227425025398764695381536) (4364988488510243797104941184751570204952234257420638491241666147972046875) := rfl
  have hInt19 : (353277492654531918103225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4364988488510243797104941184751570204952234257420638491241666147972046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1542052188686794032832897254449713281956246451813065376525550408336144959712674139604070788671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1990560396220266382009 : Int) * (876526702874531609319177200303802873537355976284227425025398764695381536 : Int) * (1542052188686794032832897254449713281956246451813065376525550408336144959712674139604070788671875 : Int) = (1744779340971571344137349476086152597866137787543309520316658857472028380503197867926581185824 : Int) * 353277492654531918103225 * 4364988488510243797104941184751570204952234257420638491241666147972046875 := rfl
  have hBridge23 : ((q11EdgeS000G015082P00LogY ^ 2) * q11EdgeS000G015082P00LogH2) = N3.frac (1744779340971571344137349476086152597866137787543309520316658857472028380503197867926581185824) (1542052188686794032832897254449713281956246451813065376525550408336144959712674139604070788671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1542052188686794032832897254449713281956246451813065376525550408336144959712674139604070788671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1542052188686794032832897254449713281956246451813065376525550408336144959712674139604070788671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1542052188686794032832897254449713281956246451813065376525550408336144959712674139604070788671875 + (1744779340971571344137349476086152597866137787543309520316658857472028380503197867926581185824 : Int) * 3) * (1542052188686794032832897254449713281956246451813065376525550408336144959712674139604070788671875 : Int) = (515762175569902915621769767625990579916614955058565101695500128302853681618061244402616844076449 : Int) * 3 * 1542052188686794032832897254449713281956246451813065376525550408336144959712674139604070788671875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G015082P00LogY ^ 2) * q11EdgeS000G015082P00LogH2)) = N3.frac (515762175569902915621769767625990579916614955058565101695500128302853681618061244402616844076449) (1542052188686794032832897254449713281956246451813065376525550408336144959712674139604070788671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1542052188686794032832897254449713281956246451813065376525550408336144959712674139604070788671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1542052188686794032832897254449713281956246451813065376525550408336144959712674139604070788671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (515762175569902915621769767625990579916614955058565101695500128302853681618061244402616844076449 : Int) * 1542052188686794032832897254449713281956246451813065376525550408336144959712674139604070788671875 = (515762175569902915621769767625990579916614955058565101695500128302853681618061244402616844076449 : Int) * 1542052188686794032832897254449713281956246451813065376525550408336144959712674139604070788671875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G015082P00LogY ^ 2) * q11EdgeS000G015082P00LogH2)) = q11EdgeS000G015082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082P00LogY ^ 2) 1 4 q11EdgeS000G015082P00LogH2 q11EdgeS000G015082P00LogH1 q11EdgeS000G015082P00LogH2_exact hBridge32
theorem q11EdgeS000G015082P00LogH0_exact : hsum (q11EdgeS000G015082P00LogY ^ 2) 0 6 = q11EdgeS000G015082P00LogH0 := by
  have hBridge1 : q11EdgeS000G015082P00LogY = N3.frac (44615696747) (594371510635) := rfl
  have hInt2 : (594371510635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (594371510635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (353277492654531918103225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44615696747 : Int) * (44615696747 : Int) * (353277492654531918103225 : Int) = (1990560396220266382009 : Int) * 594371510635 * 594371510635 := rfl
  have hBridge6 : (q11EdgeS000G015082P00LogY * q11EdgeS000G015082P00LogY) = N3.frac (1990560396220266382009) (353277492654531918103225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P00LogY ^ 2) = (q11EdgeS000G015082P00LogY * q11EdgeS000G015082P00LogY) := pow_two q11EdgeS000G015082P00LogY
  have hBridge8 : (q11EdgeS000G015082P00LogY ^ 2) = N3.frac (1990560396220266382009) (353277492654531918103225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P00LogH0 = N3.frac (545798986522261598858006631681707883281715928623920872871895787796103578778793421553142339890729644205795628671138502916) (544772330761703746316215133903946075859672288309887024766815920521633542581524650759851898182855012915305223566904296875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082P00LogH1 = N3.frac (515762175569902915621769767625990579916614955058565101695500128302853681618061244402616844076449) (1542052188686794032832897254449713281956246451813065376525550408336144959712674139604070788671875) := rfl
  have hInt19 : (353277492654531918103225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1542052188686794032832897254449713281956246451813065376525550408336144959712674139604070788671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (544772330761703746316215133903946075859672288309887024766815920521633542581524650759851898182855012915305223566904296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1990560396220266382009 : Int) * (515762175569902915621769767625990579916614955058565101695500128302853681618061244402616844076449 : Int) * (544772330761703746316215133903946075859672288309887024766815920521633542581524650759851898182855012915305223566904296875 : Int) = (1026655760557852541791497777761807422043640314033848105079867274470036197268770793290441707874631290490405104234206041 : Int) * 353277492654531918103225 * 1542052188686794032832897254449713281956246451813065376525550408336144959712674139604070788671875 := rfl
  have hBridge23 : ((q11EdgeS000G015082P00LogY ^ 2) * q11EdgeS000G015082P00LogH1) = N3.frac (1026655760557852541791497777761807422043640314033848105079867274470036197268770793290441707874631290490405104234206041) (544772330761703746316215133903946075859672288309887024766815920521633542581524650759851898182855012915305223566904296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (544772330761703746316215133903946075859672288309887024766815920521633542581524650759851898182855012915305223566904296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (544772330761703746316215133903946075859672288309887024766815920521633542581524650759851898182855012915305223566904296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 544772330761703746316215133903946075859672288309887024766815920521633542581524650759851898182855012915305223566904296875 + (1026655760557852541791497777761807422043640314033848105079867274470036197268770793290441707874631290490405104234206041 : Int) * 1) * (544772330761703746316215133903946075859672288309887024766815920521633542581524650759851898182855012915305223566904296875 : Int) = (545798986522261598858006631681707883281715928623920872871895787796103578778793421553142339890729644205795628671138502916 : Int) * 1 * 544772330761703746316215133903946075859672288309887024766815920521633542581524650759851898182855012915305223566904296875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G015082P00LogY ^ 2) * q11EdgeS000G015082P00LogH1)) = N3.frac (545798986522261598858006631681707883281715928623920872871895787796103578778793421553142339890729644205795628671138502916) (544772330761703746316215133903946075859672288309887024766815920521633542581524650759851898182855012915305223566904296875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (544772330761703746316215133903946075859672288309887024766815920521633542581524650759851898182855012915305223566904296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (544772330761703746316215133903946075859672288309887024766815920521633542581524650759851898182855012915305223566904296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (545798986522261598858006631681707883281715928623920872871895787796103578778793421553142339890729644205795628671138502916 : Int) * 544772330761703746316215133903946075859672288309887024766815920521633542581524650759851898182855012915305223566904296875 = (545798986522261598858006631681707883281715928623920872871895787796103578778793421553142339890729644205795628671138502916 : Int) * 544772330761703746316215133903946075859672288309887024766815920521633542581524650759851898182855012915305223566904296875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G015082P00LogY ^ 2) * q11EdgeS000G015082P00LogH1)) = q11EdgeS000G015082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082P00LogY ^ 2) 0 5 q11EdgeS000G015082P00LogH1 q11EdgeS000G015082P00LogH0 q11EdgeS000G015082P00LogH1_exact hBridge32
theorem q11EdgeS000G015082P00LogP0_exact : (q11EdgeS000G015082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G015082P00LogP0 := by
  have hBridge1 : q11EdgeS000G015082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G015082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G015082P00LogP1_exact : (q11EdgeS000G015082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G015082P00LogP1 := by
  have hBridge1 : q11EdgeS000G015082P00LogP1 = N3.frac (1990560396220266382009) (353277492654531918103225) := rfl
  have hBridge2 : q11EdgeS000G015082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G015082P00LogY = N3.frac (44615696747) (594371510635) := rfl
  have hInt4 : (594371510635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (594371510635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (353277492654531918103225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (44615696747 : Int) * (44615696747 : Int) * (353277492654531918103225 : Int) = (1990560396220266382009 : Int) * 594371510635 * 594371510635 := rfl
  have hBridge8 : (q11EdgeS000G015082P00LogY * q11EdgeS000G015082P00LogY) = N3.frac (1990560396220266382009) (353277492654531918103225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P00LogY ^ 2) = (q11EdgeS000G015082P00LogY * q11EdgeS000G015082P00LogY) := pow_two q11EdgeS000G015082P00LogY
  have hBridge10 : (q11EdgeS000G015082P00LogY ^ 2) = N3.frac (1990560396220266382009) (353277492654531918103225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (353277492654531918103225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (353277492654531918103225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1990560396220266382009 : Int) * (353277492654531918103225 : Int) = (1990560396220266382009 : Int) * 1 * 353277492654531918103225 := rfl
  have hBridge15 : (q11EdgeS000G015082P00LogP0 * (q11EdgeS000G015082P00LogY ^ 2)) = N3.frac (1990560396220266382009) (353277492654531918103225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (353277492654531918103225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (353277492654531918103225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1990560396220266382009 : Int) * 353277492654531918103225 = (1990560396220266382009 : Int) * 353277492654531918103225 := rfl
  have hBridge19 : (q11EdgeS000G015082P00LogP0 * (q11EdgeS000G015082P00LogY ^ 2)) = q11EdgeS000G015082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P00LogY ^ 2) 0 q11EdgeS000G015082P00LogP0 q11EdgeS000G015082P00LogP1 q11EdgeS000G015082P00LogP0_exact hBridge19
theorem q11EdgeS000G015082P00LogP2_exact : (q11EdgeS000G015082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G015082P00LogP2 := by
  have hBridge1 : q11EdgeS000G015082P00LogP2 = N3.frac (3962330691000583889243161910171334718876081) (124804986816272853351325482039286838481755400625) := rfl
  have hBridge2 : q11EdgeS000G015082P00LogP1 = N3.frac (1990560396220266382009) (353277492654531918103225) := rfl
  have hBridge3 : q11EdgeS000G015082P00LogY = N3.frac (44615696747) (594371510635) := rfl
  have hInt4 : (594371510635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (594371510635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (353277492654531918103225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (44615696747 : Int) * (44615696747 : Int) * (353277492654531918103225 : Int) = (1990560396220266382009 : Int) * 594371510635 * 594371510635 := rfl
  have hBridge8 : (q11EdgeS000G015082P00LogY * q11EdgeS000G015082P00LogY) = N3.frac (1990560396220266382009) (353277492654531918103225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P00LogY ^ 2) = (q11EdgeS000G015082P00LogY * q11EdgeS000G015082P00LogY) := pow_two q11EdgeS000G015082P00LogY
  have hBridge10 : (q11EdgeS000G015082P00LogY ^ 2) = N3.frac (1990560396220266382009) (353277492654531918103225) := hBridge9.trans hBridge8
  have hInt11 : (353277492654531918103225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (353277492654531918103225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (124804986816272853351325482039286838481755400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1990560396220266382009 : Int) * (1990560396220266382009 : Int) * (124804986816272853351325482039286838481755400625 : Int) = (3962330691000583889243161910171334718876081 : Int) * 353277492654531918103225 * 353277492654531918103225 := rfl
  have hBridge15 : (q11EdgeS000G015082P00LogP1 * (q11EdgeS000G015082P00LogY ^ 2)) = N3.frac (3962330691000583889243161910171334718876081) (124804986816272853351325482039286838481755400625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (124804986816272853351325482039286838481755400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (124804986816272853351325482039286838481755400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3962330691000583889243161910171334718876081 : Int) * 124804986816272853351325482039286838481755400625 = (3962330691000583889243161910171334718876081 : Int) * 124804986816272853351325482039286838481755400625 := rfl
  have hBridge19 : (q11EdgeS000G015082P00LogP1 * (q11EdgeS000G015082P00LogY ^ 2)) = q11EdgeS000G015082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P00LogY ^ 2) 1 q11EdgeS000G015082P00LogP1 q11EdgeS000G015082P00LogP2 q11EdgeS000G015082P00LogP1_exact hBridge19
theorem q11EdgeS000G015082P00LogP3_exact : (q11EdgeS000G015082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G015082P00LogP3 := by
  have hBridge1 : q11EdgeS000G015082P00LogP3 = N3.frac (7887258550233844148433008061592853713051357826117439480678826729) (44090792813234785829342840250015860656083174317380186780218849979515625) := rfl
  have hBridge2 : q11EdgeS000G015082P00LogP2 = N3.frac (3962330691000583889243161910171334718876081) (124804986816272853351325482039286838481755400625) := rfl
  have hBridge3 : q11EdgeS000G015082P00LogY = N3.frac (44615696747) (594371510635) := rfl
  have hInt4 : (594371510635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (594371510635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (353277492654531918103225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (44615696747 : Int) * (44615696747 : Int) * (353277492654531918103225 : Int) = (1990560396220266382009 : Int) * 594371510635 * 594371510635 := rfl
  have hBridge8 : (q11EdgeS000G015082P00LogY * q11EdgeS000G015082P00LogY) = N3.frac (1990560396220266382009) (353277492654531918103225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P00LogY ^ 2) = (q11EdgeS000G015082P00LogY * q11EdgeS000G015082P00LogY) := pow_two q11EdgeS000G015082P00LogY
  have hBridge10 : (q11EdgeS000G015082P00LogY ^ 2) = N3.frac (1990560396220266382009) (353277492654531918103225) := hBridge9.trans hBridge8
  have hInt11 : (124804986816272853351325482039286838481755400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (353277492654531918103225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44090792813234785829342840250015860656083174317380186780218849979515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3962330691000583889243161910171334718876081 : Int) * (1990560396220266382009 : Int) * (44090792813234785829342840250015860656083174317380186780218849979515625 : Int) = (7887258550233844148433008061592853713051357826117439480678826729 : Int) * 124804986816272853351325482039286838481755400625 * 353277492654531918103225 := rfl
  have hBridge15 : (q11EdgeS000G015082P00LogP2 * (q11EdgeS000G015082P00LogY ^ 2)) = N3.frac (7887258550233844148433008061592853713051357826117439480678826729) (44090792813234785829342840250015860656083174317380186780218849979515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (44090792813234785829342840250015860656083174317380186780218849979515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (44090792813234785829342840250015860656083174317380186780218849979515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7887258550233844148433008061592853713051357826117439480678826729 : Int) * 44090792813234785829342840250015860656083174317380186780218849979515625 = (7887258550233844148433008061592853713051357826117439480678826729 : Int) * 44090792813234785829342840250015860656083174317380186780218849979515625 := rfl
  have hBridge19 : (q11EdgeS000G015082P00LogP2 * (q11EdgeS000G015082P00LogY ^ 2)) = q11EdgeS000G015082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P00LogY ^ 2) 2 q11EdgeS000G015082P00LogP2 q11EdgeS000G015082P00LogP3 q11EdgeS000G015082P00LogP2_exact hBridge19
theorem q11EdgeS000G015082P00LogP4_exact : (q11EdgeS000G015082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G015082P00LogP4 := by
  have hBridge1 : q11EdgeS000G015082P00LogP4 = N3.frac (15700064504845164605536650738034777530261369319677453927129815404441765706927833918561) (15576284734210040735685830853027406888446933856697630065914650589253989492047213531354250390625) := rfl
  have hBridge2 : q11EdgeS000G015082P00LogP3 = N3.frac (7887258550233844148433008061592853713051357826117439480678826729) (44090792813234785829342840250015860656083174317380186780218849979515625) := rfl
  have hBridge3 : q11EdgeS000G015082P00LogY = N3.frac (44615696747) (594371510635) := rfl
  have hInt4 : (594371510635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (594371510635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (353277492654531918103225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (44615696747 : Int) * (44615696747 : Int) * (353277492654531918103225 : Int) = (1990560396220266382009 : Int) * 594371510635 * 594371510635 := rfl
  have hBridge8 : (q11EdgeS000G015082P00LogY * q11EdgeS000G015082P00LogY) = N3.frac (1990560396220266382009) (353277492654531918103225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P00LogY ^ 2) = (q11EdgeS000G015082P00LogY * q11EdgeS000G015082P00LogY) := pow_two q11EdgeS000G015082P00LogY
  have hBridge10 : (q11EdgeS000G015082P00LogY ^ 2) = N3.frac (1990560396220266382009) (353277492654531918103225) := hBridge9.trans hBridge8
  have hInt11 : (44090792813234785829342840250015860656083174317380186780218849979515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (353277492654531918103225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15576284734210040735685830853027406888446933856697630065914650589253989492047213531354250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7887258550233844148433008061592853713051357826117439480678826729 : Int) * (1990560396220266382009 : Int) * (15576284734210040735685830853027406888446933856697630065914650589253989492047213531354250390625 : Int) = (15700064504845164605536650738034777530261369319677453927129815404441765706927833918561 : Int) * 44090792813234785829342840250015860656083174317380186780218849979515625 * 353277492654531918103225 := rfl
  have hBridge15 : (q11EdgeS000G015082P00LogP3 * (q11EdgeS000G015082P00LogY ^ 2)) = N3.frac (15700064504845164605536650738034777530261369319677453927129815404441765706927833918561) (15576284734210040735685830853027406888446933856697630065914650589253989492047213531354250390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15576284734210040735685830853027406888446933856697630065914650589253989492047213531354250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15576284734210040735685830853027406888446933856697630065914650589253989492047213531354250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15700064504845164605536650738034777530261369319677453927129815404441765706927833918561 : Int) * 15576284734210040735685830853027406888446933856697630065914650589253989492047213531354250390625 = (15700064504845164605536650738034777530261369319677453927129815404441765706927833918561 : Int) * 15576284734210040735685830853027406888446933856697630065914650589253989492047213531354250390625 := rfl
  have hBridge19 : (q11EdgeS000G015082P00LogP3 * (q11EdgeS000G015082P00LogY ^ 2)) = q11EdgeS000G015082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P00LogY ^ 2) 3 q11EdgeS000G015082P00LogP3 q11EdgeS000G015082P00LogP4 q11EdgeS000G015082P00LogP3_exact hBridge19
theorem q11EdgeS000G015082P00LogP5_exact : (q11EdgeS000G015082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G015082P00LogP5 := by
  have hBridge1 : q11EdgeS000G015082P00LogP5 = N3.frac (31251926621448331181672385744015820730323353389887283613642787002250174473329911828949658113856664621569049) (5502750815774785316325405392969152281410831195049363886533494146683167096783077280402544426089444574902072965322265625) := rfl
  have hBridge2 : q11EdgeS000G015082P00LogP4 = N3.frac (15700064504845164605536650738034777530261369319677453927129815404441765706927833918561) (15576284734210040735685830853027406888446933856697630065914650589253989492047213531354250390625) := rfl
  have hBridge3 : q11EdgeS000G015082P00LogY = N3.frac (44615696747) (594371510635) := rfl
  have hInt4 : (594371510635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (594371510635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (353277492654531918103225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (44615696747 : Int) * (44615696747 : Int) * (353277492654531918103225 : Int) = (1990560396220266382009 : Int) * 594371510635 * 594371510635 := rfl
  have hBridge8 : (q11EdgeS000G015082P00LogY * q11EdgeS000G015082P00LogY) = N3.frac (1990560396220266382009) (353277492654531918103225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P00LogY ^ 2) = (q11EdgeS000G015082P00LogY * q11EdgeS000G015082P00LogY) := pow_two q11EdgeS000G015082P00LogY
  have hBridge10 : (q11EdgeS000G015082P00LogY ^ 2) = N3.frac (1990560396220266382009) (353277492654531918103225) := hBridge9.trans hBridge8
  have hInt11 : (15576284734210040735685830853027406888446933856697630065914650589253989492047213531354250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (353277492654531918103225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5502750815774785316325405392969152281410831195049363886533494146683167096783077280402544426089444574902072965322265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15700064504845164605536650738034777530261369319677453927129815404441765706927833918561 : Int) * (1990560396220266382009 : Int) * (5502750815774785316325405392969152281410831195049363886533494146683167096783077280402544426089444574902072965322265625 : Int) = (31251926621448331181672385744015820730323353389887283613642787002250174473329911828949658113856664621569049 : Int) * 15576284734210040735685830853027406888446933856697630065914650589253989492047213531354250390625 * 353277492654531918103225 := rfl
  have hBridge15 : (q11EdgeS000G015082P00LogP4 * (q11EdgeS000G015082P00LogY ^ 2)) = N3.frac (31251926621448331181672385744015820730323353389887283613642787002250174473329911828949658113856664621569049) (5502750815774785316325405392969152281410831195049363886533494146683167096783077280402544426089444574902072965322265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5502750815774785316325405392969152281410831195049363886533494146683167096783077280402544426089444574902072965322265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5502750815774785316325405392969152281410831195049363886533494146683167096783077280402544426089444574902072965322265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31251926621448331181672385744015820730323353389887283613642787002250174473329911828949658113856664621569049 : Int) * 5502750815774785316325405392969152281410831195049363886533494146683167096783077280402544426089444574902072965322265625 = (31251926621448331181672385744015820730323353389887283613642787002250174473329911828949658113856664621569049 : Int) * 5502750815774785316325405392969152281410831195049363886533494146683167096783077280402544426089444574902072965322265625 := rfl
  have hBridge19 : (q11EdgeS000G015082P00LogP4 * (q11EdgeS000G015082P00LogY ^ 2)) = q11EdgeS000G015082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P00LogY ^ 2) 4 q11EdgeS000G015082P00LogP4 q11EdgeS000G015082P00LogP5 q11EdgeS000G015082P00LogP4_exact hBridge19
theorem q11EdgeS000G015082P00LogP6_exact : (q11EdgeS000G015082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G015082P00LogP6 := by
  have hBridge1 : q11EdgeS000G015082P00LogP6 = N3.frac (62208847438236881018246106957790682840995257986547038793207914627636728276605737602008502460384848675686374824588527568004839441) (1943998010899596239683022215202473069608229595497549922348450685578582272826173441126080771116992714652496528338484368170408989482109619140625) := rfl
  have hBridge2 : q11EdgeS000G015082P00LogP5 = N3.frac (31251926621448331181672385744015820730323353389887283613642787002250174473329911828949658113856664621569049) (5502750815774785316325405392969152281410831195049363886533494146683167096783077280402544426089444574902072965322265625) := rfl
  have hBridge3 : q11EdgeS000G015082P00LogY = N3.frac (44615696747) (594371510635) := rfl
  have hInt4 : (594371510635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (594371510635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (353277492654531918103225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (44615696747 : Int) * (44615696747 : Int) * (353277492654531918103225 : Int) = (1990560396220266382009 : Int) * 594371510635 * 594371510635 := rfl
  have hBridge8 : (q11EdgeS000G015082P00LogY * q11EdgeS000G015082P00LogY) = N3.frac (1990560396220266382009) (353277492654531918103225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P00LogY ^ 2) = (q11EdgeS000G015082P00LogY * q11EdgeS000G015082P00LogY) := pow_two q11EdgeS000G015082P00LogY
  have hBridge10 : (q11EdgeS000G015082P00LogY ^ 2) = N3.frac (1990560396220266382009) (353277492654531918103225) := hBridge9.trans hBridge8
  have hInt11 : (5502750815774785316325405392969152281410831195049363886533494146683167096783077280402544426089444574902072965322265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (353277492654531918103225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1943998010899596239683022215202473069608229595497549922348450685578582272826173441126080771116992714652496528338484368170408989482109619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31251926621448331181672385744015820730323353389887283613642787002250174473329911828949658113856664621569049 : Int) * (1990560396220266382009 : Int) * (1943998010899596239683022215202473069608229595497549922348450685578582272826173441126080771116992714652496528338484368170408989482109619140625 : Int) = (62208847438236881018246106957790682840995257986547038793207914627636728276605737602008502460384848675686374824588527568004839441 : Int) * 5502750815774785316325405392969152281410831195049363886533494146683167096783077280402544426089444574902072965322265625 * 353277492654531918103225 := rfl
  have hBridge15 : (q11EdgeS000G015082P00LogP5 * (q11EdgeS000G015082P00LogY ^ 2)) = N3.frac (62208847438236881018246106957790682840995257986547038793207914627636728276605737602008502460384848675686374824588527568004839441) (1943998010899596239683022215202473069608229595497549922348450685578582272826173441126080771116992714652496528338484368170408989482109619140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1943998010899596239683022215202473069608229595497549922348450685578582272826173441126080771116992714652496528338484368170408989482109619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1943998010899596239683022215202473069608229595497549922348450685578582272826173441126080771116992714652496528338484368170408989482109619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62208847438236881018246106957790682840995257986547038793207914627636728276605737602008502460384848675686374824588527568004839441 : Int) * 1943998010899596239683022215202473069608229595497549922348450685578582272826173441126080771116992714652496528338484368170408989482109619140625 = (62208847438236881018246106957790682840995257986547038793207914627636728276605737602008502460384848675686374824588527568004839441 : Int) * 1943998010899596239683022215202473069608229595497549922348450685578582272826173441126080771116992714652496528338484368170408989482109619140625 := rfl
  have hBridge19 : (q11EdgeS000G015082P00LogP5 * (q11EdgeS000G015082P00LogY ^ 2)) = q11EdgeS000G015082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P00LogY ^ 2) 5 q11EdgeS000G015082P00LogP5 q11EdgeS000G015082P00LogP6 q11EdgeS000G015082P00LogP5_exact hBridge19
def q11EdgeS000G015082P00LogPositive : QI := ⟨((844812282943 : Rat) / 549755813888), ((13200191921 : Rat) / 8589934592)⟩
theorem q11EdgeS000G015082P00LogPositive_exact : logPos q11EdgeS000G015082P00LogArgument q11EdgeS000G015082P00LogK = q11EdgeS000G015082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G015082P00LogArgument q11EdgeS000G015082P00LogK q11EdgeS000G015082P00LogDown q11EdgeS000G015082P00LogUp q11EdgeS000G015082P00LogY q11EdgeS000G015082P00LogH0 q11EdgeS000G015082P00LogP6 q11EdgeS000G015082P00LogPositive
    q11EdgeS000G015082P00LogDown_exact q11EdgeS000G015082P00LogUp_exact q11EdgeS000G015082P00LogY_exact q11EdgeS000G015082P00LogH0_exact q11EdgeS000G015082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082P00LogDown = N3.frac (319493603691) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G015082P00LogUp = N3.frac (1277974414765) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G015082P00LogY = N3.frac (44615696747) (594371510635) := rfl
  have hBridge7 : q11EdgeS000G015082P00LogH0 = N3.frac (545798986522261598858006631681707883281715928623920872871895787796103578778793421553142339890729644205795628671138502916) (544772330761703746316215133903946075859672288309887024766815920521633542581524650759851898182855012915305223566904296875) := rfl
  have hBridge8 : q11EdgeS000G015082P00LogP6 = N3.frac (62208847438236881018246106957790682840995257986547038793207914627636728276605737602008502460384848675686374824588527568004839441) (1943998010899596239683022215202473069608229595497549922348450685578582272826173441126080771116992714652496528338484368170408989482109619140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (319493603691 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 319493603690 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G015082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (594371510635 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 594371510634 rfl
  have hInt15 : (0 : Int) * 594371510635 ≤ (44615696747 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44615696747 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G015082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (594371510635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (544772330761703746316215133903946075859672288309887024766815920521633542581524650759851898182855012915305223566904296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (323797153186983735904307605534137234096293724278794801916838037299411425902067404313623973331815745483652401043567309924066259765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (44615696747 : Int) * (545798986522261598858006631681707883281715928623920872871895787796103578778793421553142339890729644205795628671138502916 : Int) * (323797153186983735904307605534137234096293724278794801916838037299411425902067404313623973331815745483652401043567309924066259765625 : Int) = (24351202067497163659252185392026001547536309041284350674176041447297620738996071890573532381490794922448983428649734037335831214252 : Int) * 594371510635 * 544772330761703746316215133903946075859672288309887024766815920521633542581524650759851898182855012915305223566904296875 := rfl
  have hBridge21 : (q11EdgeS000G015082P00LogY * q11EdgeS000G015082P00LogH0) = N3.frac (24351202067497163659252185392026001547536309041284350674176041447297620738996071890573532381490794922448983428649734037335831214252) (323797153186983735904307605534137234096293724278794801916838037299411425902067404313623973331815745483652401043567309924066259765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (323797153186983735904307605534137234096293724278794801916838037299411425902067404313623973331815745483652401043567309924066259765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (323797153186983735904307605534137234096293724278794801916838037299411425902067404313623973331815745483652401043567309924066259765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (24351202067497163659252185392026001547536309041284350674176041447297620738996071890573532381490794922448983428649734037335831214252 : Int) * (323797153186983735904307605534137234096293724278794801916838037299411425902067404313623973331815745483652401043567309924066259765625 : Int) = (48702404134994327318504370784052003095072618082568701348352082894595241477992143781147064762981589844897966857299468074671662428504 : Int) * 1 * 323797153186983735904307605534137234096293724278794801916838037299411425902067404313623973331815745483652401043567309924066259765625 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G015082P00LogY * q11EdgeS000G015082P00LogH0)) = N3.frac (48702404134994327318504370784052003095072618082568701348352082894595241477992143781147064762981589844897966857299468074671662428504) (323797153186983735904307605534137234096293724278794801916838037299411425902067404313623973331815745483652401043567309924066259765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (594371510635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1943998010899596239683022215202473069608229595497549922348450685578582272826173441126080771116992714652496528338484368170408989482109619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1155457034409828212291963447612157980770948932303793741787575580839143354501324418968624863425832636126293860622638040515779502184265320635277791748046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (44615696747 : Int) * (62208847438236881018246106957790682840995257986547038793207914627636728276605737602008502460384848675686374824588527568004839441 : Int) * (1155457034409828212291963447612157980770948932303793741787575580839143354501324418968624863425832636126293860622638040515779502184265320635277791748046875 : Int) = (2775491072284764495861188881842115834735900849992812488448609162346905694068281523331466323888133789427907851253617065029353336328080998427 : Int) * 594371510635 * 1943998010899596239683022215202473069608229595497549922348450685578582272826173441126080771116992714652496528338484368170408989482109619140625 := rfl
  have hBridge31 : (q11EdgeS000G015082P00LogY * q11EdgeS000G015082P00LogP6) = N3.frac (2775491072284764495861188881842115834735900849992812488448609162346905694068281523331466323888133789427907851253617065029353336328080998427) (1155457034409828212291963447612157980770948932303793741787575580839143354501324418968624863425832636126293860622638040515779502184265320635277791748046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (594371510635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (594371510635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (353277492654531918103225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (44615696747 : Int) * (44615696747 : Int) * (353277492654531918103225 : Int) = (1990560396220266382009 : Int) * 594371510635 * 594371510635 := rfl
  have hBridge36 : (q11EdgeS000G015082P00LogY * q11EdgeS000G015082P00LogY) = N3.frac (1990560396220266382009) (353277492654531918103225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G015082P00LogY ^ 2) = (q11EdgeS000G015082P00LogY * q11EdgeS000G015082P00LogY) := pow_two q11EdgeS000G015082P00LogY
  have hBridge38 : (q11EdgeS000G015082P00LogY ^ 2) = N3.frac (1990560396220266382009) (353277492654531918103225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (353277492654531918103225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (353277492654531918103225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 353277492654531918103225 - (1990560396220266382009 : Int) * 1) * (353277492654531918103225 : Int) = (351286932258311651721216 : Int) * 1 * 353277492654531918103225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G015082P00LogY ^ 2)) = N3.frac (351286932258311651721216) (353277492654531918103225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1155457034409828212291963447612157980770948932303793741787575580839143354501324418968624863425832636126293860622638040515779502184265320635277791748046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (353277492654531918103225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1148946551687172892748281136331784120242360149551991746952531287743671466510579793742384220790965117517384158698840692496305395807405318183321600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (351286932258311651721216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (2775491072284764495861188881842115834735900849992812488448609162346905694068281523331466323888133789427907851253617065029353336328080998427 : Int) * 353277492654531918103225 * (1148946551687172892748281136331784120242360149551991746952531287743671466510579793742384220790965117517384158698840692496305395807405318183321600000000000 : Int) = (2775491072284764495861188881842115834735900849992812488448609162346905694068281523331466323888133789427907851253617065029353336328080998427 : Int) * 1155457034409828212291963447612157980770948932303793741787575580839143354501324418968624863425832636126293860622638040515779502184265320635277791748046875 * (351286932258311651721216 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G015082P00LogY * q11EdgeS000G015082P00LogP6) / ((1 : Rat) - (q11EdgeS000G015082P00LogY ^ 2))) = N3.frac (2775491072284764495861188881842115834735900849992812488448609162346905694068281523331466323888133789427907851253617065029353336328080998427) (1148946551687172892748281136331784120242360149551991746952531287743671466510579793742384220790965117517384158698840692496305395807405318183321600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1148946551687172892748281136331784120242360149551991746952531287743671466510579793742384220790965117517384158698840692496305395807405318183321600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (574473275843586446374140568165892060121180074775995873476265643871835733255289896871192110395482558758692079349420346248152697903702659091660800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (2775491072284764495861188881842115834735900849992812488448609162346905694068281523331466323888133789427907851253617065029353336328080998427 : Int) * (574473275843586446374140568165892060121180074775995873476265643871835733255289896871192110395482558758692079349420346248152697903702659091660800000000000 : Int) = (2775491072284764495861188881842115834735900849992812488448609162346905694068281523331466323888133789427907851253617065029353336328080998427 : Int) * 1 * 1148946551687172892748281136331784120242360149551991746952531287743671466510579793742384220790965117517384158698840692496305395807405318183321600000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G015082P00LogY * q11EdgeS000G015082P00LogP6) / ((1 : Rat) - (q11EdgeS000G015082P00LogY ^ 2)))) = N3.frac (2775491072284764495861188881842115834735900849992812488448609162346905694068281523331466323888133789427907851253617065029353336328080998427) (574473275843586446374140568165892060121180074775995873476265643871835733255289896871192110395482558758692079349420346248152697903702659091660800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G015082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G015082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G015082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G015082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1277974414765 : Int) * 274877906944 - (319493603691 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS000G015082P00LogUp - q11EdgeS000G015082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1277974414764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (319493603691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1277974414764 : Int) = (1 : Int) * 1099511627776 * (319493603691 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G015082P00LogUp - q11EdgeS000G015082P00LogDown) / q11EdgeS000G015082P00LogDown) = N3.frac (1) (1277974414764) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (323797153186983735904307605534137234096293724278794801916838037299411425902067404313623973331815745483652401043567309924066259765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (574473275843586446374140568165892060121180074775995873476265643871835733255289896871192110395482558758692079349420346248152697903702659091660800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (6319206034279450910115546249824812661332980822535954608238922082590193065808188865583113214350308146345612872843623808729679676940729250008268800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((48702404134994327318504370784052003095072618082568701348352082894595241477992143781147064762981589844897966857299468074671662428504 : Int) * 574473275843586446374140568165892060121180074775995873476265643871835733255289896871192110395482558758692079349420346248152697903702659091660800000000000 - (2775491072284764495861188881842115834735900849992812488448609162346905694068281523331466323888133789427907851253617065029353336328080998427 : Int) * 323797153186983735904307605534137234096293724278794801916838037299411425902067404313623973331815745483652401043567309924066259765625) * (6319206034279450910115546249824812661332980822535954608238922082590193065808188865583113214350308146345612872843623808729679676940729250008268800000000000 : Int) = (950473230121451110488524417991734323311724736290787304085290931568663894968539591193713266921141843375438466410392403692169225023015848307296801672347351 : Int) * 323797153186983735904307605534137234096293724278794801916838037299411425902067404313623973331815745483652401043567309924066259765625 * 574473275843586446374140568165892060121180074775995873476265643871835733255289896871192110395482558758692079349420346248152697903702659091660800000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G015082P00LogY * q11EdgeS000G015082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G015082P00LogY * q11EdgeS000G015082P00LogP6) / ((1 : Rat) - (q11EdgeS000G015082P00LogY ^ 2))))) = N3.frac (950473230121451110488524417991734323311724736290787304085290931568663894968539591193713266921141843375438466410392403692169225023015848307296801672347351) (6319206034279450910115546249824812661332980822535954608238922082590193065808188865583113214350308146345612872843623808729679676940729250008268800000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G015082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (6319206034279450910115546249824812661332980822535954608238922082590193065808188865583113214350308146345612872843623808729679676940729250008268800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (61710996428510262794097131345945436145829890845077681721083223462794854158283094390460089983889727991656375711363513757125778095124309082112000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((950473230121451110488524417991734323311724736290787304085290931568663894968539591193713266921141843375438466410392403692169225023015848307296801672347351 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 6319206034279450910115546249824812661332980822535954608238922082590193065808188865583113214350308146345612872843623808729679676940729250008268800000000000) * (61710996428510262794097131345945436145829890845077681721083223462794854158283094390460089983889727991656375711363513757125778095124309082112000000000000000000000 : Int) = (94831571505838282493626312787715299843110190897938012025259401236118390814517383080603999435928380789018219551235205932672708459394022331177112033274611299306783 : Int) * 6319206034279450910115546249824812661332980822535954608238922082590193065808188865583113214350308146345612872843623808729679676940729250008268800000000000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G015082P00LogY * q11EdgeS000G015082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G015082P00LogY * q11EdgeS000G015082P00LogP6) / ((1 : Rat) - (q11EdgeS000G015082P00LogY ^ 2))))) + ((q11EdgeS000G015082P00LogK : Rat) * L2.lo)) = N3.frac (94831571505838282493626312787715299843110190897938012025259401236118390814517383080603999435928380789018219551235205932672708459394022331177112033274611299306783) (61710996428510262794097131345945436145829890845077681721083223462794854158283094390460089983889727991656375711363513757125778095124309082112000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (323797153186983735904307605534137234096293724278794801916838037299411425902067404313623973331815745483652401043567309924066259765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (574473275843586446374140568165892060121180074775995873476265643871835733255289896871192110395482558758692079349420346248152697903702659091660800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1263841206855890182023109249964962532266596164507190921647784416518038613161637773116622642870061629269122574568724761745935935388145850001653760000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((48702404134994327318504370784052003095072618082568701348352082894595241477992143781147064762981589844897966857299468074671662428504 : Int) * 574473275843586446374140568165892060121180074775995873476265643871835733255289896871192110395482558758692079349420346248152697903702659091660800000000000 + (2775491072284764495861188881842115834735900849992812488448609162346905694068281523331466323888133789427907851253617065029353336328080998427 : Int) * 323797153186983735904307605534137234096293724278794801916838037299411425902067404313623973331815745483652401043567309924066259765625) * (1263841206855890182023109249964962532266596164507190921647784416518038613161637773116622642870061629269122574568724761745935935388145850001653760000000000 : Int) = (190094646024302434258422936562128653893425052567830298780798154688681952874022244623796553822931027126912801070751963532979360919689298816139203890862549 : Int) * 323797153186983735904307605534137234096293724278794801916838037299411425902067404313623973331815745483652401043567309924066259765625 * 574473275843586446374140568165892060121180074775995873476265643871835733255289896871192110395482558758692079349420346248152697903702659091660800000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G015082P00LogY * q11EdgeS000G015082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G015082P00LogY * q11EdgeS000G015082P00LogP6) / ((1 : Rat) - (q11EdgeS000G015082P00LogY ^ 2))))) = N3.frac (190094646024302434258422936562128653893425052567830298780798154688681952874022244623796553822931027126912801070751963532979360919689298816139203890862549) (1263841206855890182023109249964962532266596164507190921647784416518038613161637773116622642870061629269122574568724761745935935388145850001653760000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1263841206855890182023109249964962532266596164507190921647784416518038613161637773116622642870061629269122574568724761745935935388145850001653760000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1277974414764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1263841206855890182023109249964962532266596164507190921647784416518038613161637773116622642870061629269122574568724761745935935388145850001653760000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((190094646024302434258422936562128653893425052567830298780798154688681952874022244623796553822931027126912801070751963532979360919689298816139203890862549 : Int) * 1277974414764 + (1 : Int) * 1263841206855890182023109249964962532266596164507190921647784416518038613161637773116622642870061629269122574568724761745935935388145850001653760000000000) * (1263841206855890182023109249964962532266596164507190921647784416518038613161637773116622642870061629269122574568724761745935935388145850001653760000000000 : Int) = (190094646025291375188894756877572495423233541835044149561660351922834925305616769234852985325376982179500694249880956788171537180879386516783043890862549 : Int) * 1263841206855890182023109249964962532266596164507190921647784416518038613161637773116622642870061629269122574568724761745935935388145850001653760000000000 * 1277974414764 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G015082P00LogY * q11EdgeS000G015082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G015082P00LogY * q11EdgeS000G015082P00LogP6) / ((1 : Rat) - (q11EdgeS000G015082P00LogY ^ 2))))) + ((q11EdgeS000G015082P00LogUp - q11EdgeS000G015082P00LogDown) / q11EdgeS000G015082P00LogDown)) = N3.frac (190094646025291375188894756877572495423233541835044149561660351922834925305616769234852985325376982179500694249880956788171537180879386516783043890862549) (1263841206855890182023109249964962532266596164507190921647784416518038613161637773116622642870061629269122574568724761745935935388145850001653760000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G015082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1263841206855890182023109249964962532266596164507190921647784416518038613161637773116622642870061629269122574568724761745935935388145850001653760000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (61710996428510262794097131345945436145829890845077681721083223462794854158283094390460089983889727991656375711363513757125778095124309082112000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((190094646025291375188894756877572495423233541835044149561660351922834925305616769234852985325376982179500694249880956788171537180879386516783043890862549 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1263841206855890182023109249964962532266596164507190921647784416518038613161637773116622642870061629269122574568724761745935935388145850001653760000000000) * (61710996428510262794097131345945436145829890845077681721083223462794854158283094390460089983889727991656375711363513757125778095124309082112000000000000000000000 : Int) = (94831571505887166922030490311784509370694898567704448246408588635440486915845723892574038946058844121569305794083965664522119461611486509830215325616865718252257 : Int) * 1263841206855890182023109249964962532266596164507190921647784416518038613161637773116622642870061629269122574568724761745935935388145850001653760000000000 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G015082P00LogY * q11EdgeS000G015082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G015082P00LogY * q11EdgeS000G015082P00LogP6) / ((1 : Rat) - (q11EdgeS000G015082P00LogY ^ 2))))) + ((q11EdgeS000G015082P00LogUp - q11EdgeS000G015082P00LogDown) / q11EdgeS000G015082P00LogDown)) + ((q11EdgeS000G015082P00LogK : Rat) * L2.hi)) = N3.frac (94831571505887166922030490311784509370694898567704448246408588635440486915845723892574038946058844121569305794083965664522119461611486509830215325616865718252257) (61710996428510262794097131345945436145829890845077681721083223462794854158283094390460089983889727991656375711363513757125778095124309082112000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (61710996428510262794097131345945436145829890845077681721083223462794854158283094390460089983889727991656375711363513757125778095124309082112000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1689624565886 : Int) * 61710996428510262794097131345945436145829890845077681721083223462794854158283094390460089983889727991656375711363513757125778095124309082112000000000000000000000 ≤ (94831571505838282493626312787715299843110190897938012025259401236118390814517383080603999435928380789018219551235205932672708459394022331177112033274611299306783 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26240264811048564574793232417241104408779025905907904769353278855979072228773514215221387492363362303278137448310287364627945847465477829252945314483316728004608 rfl
  have hInt114 : (94831571505838282493626312787715299843110190897938012025259401236118390814517383080603999435928380789018219551235205932672708459394022331177112033274611299306783 : Int) * 1099511627776 < ((1689624565886 : Int)+1) * 61710996428510262794097131345945436145829890845077681721083223462794854158283094390460089983889727991656375711363513757125778095124309082112000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35470731617461698219303898928704331737050864939169776951729944606815781929509580175238702491526365688378238263053226392497832247658831252859054685516683271995391 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G015082P00LogY * q11EdgeS000G015082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G015082P00LogY * q11EdgeS000G015082P00LogP6) / ((1 : Rat) - (q11EdgeS000G015082P00LogY ^ 2))))) + ((q11EdgeS000G015082P00LogK : Rat) * L2.lo))) = N3.frac (1689624565886) 1099511627776 := root129_rdn_cert (1689624565886 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (61710996428510262794097131345945436145829890845077681721083223462794854158283094390460089983889727991656375711363513757125778095124309082112000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1689624565888 : Int)-1) * 61710996428510262794097131345945436145829890845077681721083223462794854158283094390460089983889727991656375711363513757125778095124309082112000000000000000000000 < (94831571505887166922030490311784509370694898567704448246408588635440486915845723892574038946058844121569305794083965664522119461611486509830215325616865718252257 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18278265830114861308506088027565571972955286307059577816576058689011660080962106951340678406800075863221613885413935562469752358185640944237897194750487855890431 rfl
  have hInt118 : (94831571505887166922030490311784509370694898567704448246408588635440486915845723892574038946058844121569305794083965664522119461611486509830215325616865718252257 : Int) * 1099511627776 ≤ (1689624565888 : Int) * 61710996428510262794097131345945436145829890845077681721083223462794854158283094390460089983889727991656375711363513757125778095124309082112000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43432730598395401485591043318379864172874604538018103904507164773783194077320987439119411577089652128434761825949578194656025736938668137874102805249512144109568 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G015082P00LogY * q11EdgeS000G015082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G015082P00LogY * q11EdgeS000G015082P00LogP6) / ((1 : Rat) - (q11EdgeS000G015082P00LogY ^ 2))))) + ((q11EdgeS000G015082P00LogUp - q11EdgeS000G015082P00LogDown) / q11EdgeS000G015082P00LogDown)) + ((q11EdgeS000G015082P00LogK : Rat) * L2.hi))) = N3.frac (1689624565888) 1099511627776 := root129_rup_cert (1689624565888 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G015082P00LogPositive.lo = N3.frac (844812282943) (549755813888) := rfl
  have hBridge121 : q11EdgeS000G015082P00LogPositive.hi = N3.frac (13200191921) (8589934592) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1689624565886 : Int) * 549755813888 = (844812282943 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G015082P00LogY * q11EdgeS000G015082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G015082P00LogY * q11EdgeS000G015082P00LogP6) / ((1 : Rat) - (q11EdgeS000G015082P00LogY ^ 2))))) + ((q11EdgeS000G015082P00LogK : Rat) * L2.lo))) = q11EdgeS000G015082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1689624565888 : Int) * 8589934592 = (13200191921 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G015082P00LogY * q11EdgeS000G015082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G015082P00LogY * q11EdgeS000G015082P00LogP6) / ((1 : Rat) - (q11EdgeS000G015082P00LogY ^ 2))))) + ((q11EdgeS000G015082P00LogUp - q11EdgeS000G015082P00LogDown) / q11EdgeS000G015082P00LogDown)) + ((q11EdgeS000G015082P00LogK : Rat) * L2.hi))) = q11EdgeS000G015082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G015082P00LogValue : QI := ⟨((844812282943 : Rat) / 549755813888), ((13200191921 : Rat) / 8589934592)⟩
theorem q11EdgeS000G015082P00LogValue_exact : logI q11EdgeS000G015082P00LogArgument = q11EdgeS000G015082P00LogValue := by
  refine q11LogI082_exact q11EdgeS000G015082P00LogArgument q11EdgeS000G015082P00LogK q11EdgeS000G015082P00LogPositive q11EdgeS000G015082P00LogValue q11EdgeS000G015082P00LogK_exact q11EdgeS000G015082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082P00LogArgument = N3.frac (116263955893696553328769250060937939279942241) (25007067809707036093241710360074456025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25007067809707036093241710360074456025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25007067809707036093241710360074456024999999 rfl
  have hInt7 : (0 : Int) * 25007067809707036093241710360074456025000000 < (116263955893696553328769250060937939279942241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116263955893696553328769250060937939279942240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G015082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G015082P00LogPositive.lo = N3.frac (844812282943) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G015082P00LogPositive.hi = N3.frac (13200191921) (8589934592) := rfl
  have hBridge11 : q11EdgeS000G015082P00LogValue.lo = N3.frac (844812282943) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G015082P00LogValue.hi = N3.frac (13200191921) (8589934592) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (844812282943 : Int) * 549755813888 = (844812282943 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G015082P00LogPositive.lo = q11EdgeS000G015082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (13200191921 : Int) * 8589934592 = (13200191921 : Int) * 8589934592 := rfl
  have hBridge20 : q11EdgeS000G015082P00LogPositive.hi = q11EdgeS000G015082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G015082P00AtanMagnitude : Rat := ((10781717166244263392079 : Rat) / 136128030950000000000)
def q11EdgeS000G015082P00AtanReduced : Rat := ((136128030950000000000 : Rat) / 10781717166244263392079)
def q11EdgeS000G015082P00AtanRatio : Rat := ((136128030950000000000 : Rat) / 10781717166244263392079)
def q11EdgeS000G015082P00AtanDown : Rat := ((13882236993 : Rat) / 1099511627776)
def q11EdgeS000G015082P00AtanUp : Rat := ((6941118497 : Rat) / 549755813888)
def q11EdgeS000G015082P00AtanIndex : Nat := 0
theorem q11EdgeS000G015082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G015082P00AtanArgument = q11EdgeS000G015082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G015082P00AtanArgument = N3.frac (10781717166244263392079) (136128030950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (136128030950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136128030949999999999 rfl
  have hInt5 : (0 : Int) * 136128030950000000000 ≤ (10781717166244263392079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10781717166244263392079 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G015082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G015082P00AtanMagnitude = N3.frac (10781717166244263392079) (136128030950000000000) := rfl
  have hInt8 : (136128030950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (136128030950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10781717166244263392079 : Int) * 136128030950000000000 = (10781717166244263392079 : Int) * 136128030950000000000 := rfl
  have hBridge11 : q11EdgeS000G015082P00AtanArgument = q11EdgeS000G015082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G015082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G015082P00AtanMagnitude = q11EdgeS000G015082P00AtanReduced := by
  have hBridge1 : q11EdgeS000G015082P00AtanMagnitude = N3.frac (10781717166244263392079) (136128030950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (136128030950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136128030949999999999 rfl
  have hInt5 : (1 : Int) * 136128030950000000000 < (10781717166244263392079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10645589135294263392078 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G015082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (136128030950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10781717166244263392079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10781717166244263392079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 136128030950000000000 * (10781717166244263392079 : Int) = (136128030950000000000 : Int) * 1 * (10781717166244263392079 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G015082P00AtanMagnitude) = N3.frac (136128030950000000000) (10781717166244263392079) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G015082P00AtanReduced = N3.frac (136128030950000000000) (10781717166244263392079) := rfl
  have hInt14 : (10781717166244263392079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (10781717166244263392079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (136128030950000000000 : Int) * 10781717166244263392079 = (136128030950000000000 : Int) * 10781717166244263392079 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G015082P00AtanMagnitude) = q11EdgeS000G015082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G015082P00AtanIndex_exact : atIdx q11EdgeS000G015082P00AtanReduced = q11EdgeS000G015082P00AtanIndex := by
  have hBridge1 : q11EdgeS000G015082P00AtanReduced = N3.frac (136128030950000000000) (10781717166244263392079) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (10781717166244263392079 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10781717166244263392078 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (136128030950000000000 : Int) * 8 < (1 : Int) * 10781717166244263392079 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9692692918644263392078 rfl
  have hBridge13 : q11EdgeS000G015082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G015082P00AtanIndex]
theorem q11EdgeS000G015082P00AtanRatio_exact : (q11EdgeS000G015082P00AtanReduced - (q11EdgeS000G015082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G015082P00AtanReduced * ((q11EdgeS000G015082P00AtanIndex : Rat) / 4)) = q11EdgeS000G015082P00AtanRatio := by
  have hBridge1 : q11EdgeS000G015082P00AtanReduced = N3.frac (136128030950000000000) (10781717166244263392079) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G015082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G015082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G015082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G015082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (10781717166244263392079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10781717166244263392079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((136128030950000000000 : Int) * 1 - (0 : Int) * 10781717166244263392079) * (10781717166244263392079 : Int) = (136128030950000000000 : Int) * 10781717166244263392079 * 1 := rfl
  have hBridge16 : (q11EdgeS000G015082P00AtanReduced - ((q11EdgeS000G015082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (136128030950000000000) (10781717166244263392079) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (10781717166244263392079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (136128030950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 10781717166244263392079 * 1 := rfl
  have hBridge22 : (q11EdgeS000G015082P00AtanReduced * ((q11EdgeS000G015082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G015082P00AtanReduced * ((q11EdgeS000G015082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (10781717166244263392079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10781717166244263392079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (136128030950000000000 : Int) * 1 * (10781717166244263392079 : Int) = (136128030950000000000 : Int) * 10781717166244263392079 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G015082P00AtanReduced - ((q11EdgeS000G015082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G015082P00AtanReduced * ((q11EdgeS000G015082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (136128030950000000000) (10781717166244263392079) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G015082P00AtanRatio = N3.frac (136128030950000000000) (10781717166244263392079) := rfl
  have hInt35 : (10781717166244263392079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (10781717166244263392079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (136128030950000000000 : Int) * 10781717166244263392079 = (136128030950000000000 : Int) * 10781717166244263392079 := rfl
  have hBridge38 : ((q11EdgeS000G015082P00AtanReduced - ((q11EdgeS000G015082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G015082P00AtanReduced * ((q11EdgeS000G015082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G015082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G015082P00AtanDown_exact : rdn q11EdgeS000G015082P00AtanRatio = q11EdgeS000G015082P00AtanDown := by
  have hBridge1 : q11EdgeS000G015082P00AtanRatio = N3.frac (136128030950000000000) (10781717166244263392079) := rfl
  have hInt2 : 0 < (10781717166244263392079 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (13882236993 : Int) * 10781717166244263392079 ≤ (136128030950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2476963531645243021553 rfl
  have hInt4 : (136128030950000000000 : Int) * 1099511627776 < ((13882236993 : Int)+1) * 10781717166244263392079 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8304753634599020370525 rfl
  have hBridge5 : (rdn q11EdgeS000G015082P00AtanRatio) = N3.frac (13882236993) 1099511627776 := root129_rdn_cert (13882236993 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G015082P00AtanDown = N3.frac (13882236993) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13882236993 : Int) * 1099511627776 = (13882236993 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G015082P00AtanRatio) = q11EdgeS000G015082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G015082P00AtanUp_exact : rup q11EdgeS000G015082P00AtanRatio = q11EdgeS000G015082P00AtanUp := by
  have hBridge1 : q11EdgeS000G015082P00AtanRatio = N3.frac (136128030950000000000) (10781717166244263392079) := rfl
  have hInt2 : 0 < (10781717166244263392079 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((13882236994 : Int)-1) * 10781717166244263392079 < (136128030950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2476963531645243021552 rfl
  have hInt4 : (136128030950000000000 : Int) * 1099511627776 ≤ (13882236994 : Int) * 10781717166244263392079 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8304753634599020370526 rfl
  have hBridge5 : (rup q11EdgeS000G015082P00AtanRatio) = N3.frac (13882236994) 1099511627776 := root129_rup_cert (13882236994 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G015082P00AtanUp = N3.frac (6941118497) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13882236994 : Int) * 549755813888 = (6941118497 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G015082P00AtanRatio) = q11EdgeS000G015082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G015082P00AtanH0 : Rat := ((994113380988200680703032750878177531444191645659638959118366450252285069249935092552921918050700291576304467174498022815837 : Rat) / (385 * 2 ^ 400))
def q11EdgeS000G015082P00AtanH1 : Rat := ((822276362148455145181989859097614163264917808949353140111818461214424969975817293287477467507954281 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS000G015082P00AtanH2 : Rat := ((136031734856636197411339319249612226313536519875082215328285098759937899357 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G015082P00AtanH3 : Rat := ((16074524997648051664604161808688710607594247300871 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G015082P00AtanH4 : Rat := ((13296449567225552562629495 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G015082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G015082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G015082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G015082P00AtanP1 : Rat := ((192716503929817682049 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G015082P00AtanP2 : Rat := ((37139650886931434088659231144975256838401 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G015082P00AtanP3 : Rat := ((7157423676103378478137072015640866580890878418643453991563649 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G015082P00AtanP4 : Rat := ((1379353668003146858749114402552634636637831550920760985726072954622335914228236801 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G015082P00AtanP5 : Rat := ((265824216580336885922036192646715190022530800553095390646822387156663793011782880114171324050098885249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G015082P00AtanP6 : Rat := ((51228713679245200110024942345871898635176563433011170565862001798158906169356630293091620446434890974113756478464018195201 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G015082P00AtanH6_exact : hsum (-q11EdgeS000G015082P00AtanDown ^ 2) 6 0 = q11EdgeS000G015082P00AtanH6 := by
  have hBridge1 : q11EdgeS000G015082P00AtanDown = N3.frac (13882236993) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13882236993 : Int) * (13882236993 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (192716503929817682049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G015082P00AtanDown * q11EdgeS000G015082P00AtanDown) = N3.frac (192716503929817682049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P00AtanDown ^ 2) = (q11EdgeS000G015082P00AtanDown * q11EdgeS000G015082P00AtanDown) := pow_two q11EdgeS000G015082P00AtanDown
  have hBridge8 : (q11EdgeS000G015082P00AtanDown ^ 2) = N3.frac (192716503929817682049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082P00AtanDown ^ 2)) = N3.frac (-192716503929817682049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (192716503929817682049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G015082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G015082P00AtanH5_exact : hsum (-q11EdgeS000G015082P00AtanDown ^ 2) 5 1 = q11EdgeS000G015082P00AtanH5 := by
  have hBridge1 : q11EdgeS000G015082P00AtanDown = N3.frac (13882236993) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13882236993 : Int) * (13882236993 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (192716503929817682049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G015082P00AtanDown * q11EdgeS000G015082P00AtanDown) = N3.frac (192716503929817682049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P00AtanDown ^ 2) = (q11EdgeS000G015082P00AtanDown * q11EdgeS000G015082P00AtanDown) := pow_two q11EdgeS000G015082P00AtanDown
  have hBridge8 : (q11EdgeS000G015082P00AtanDown ^ 2) = N3.frac (192716503929817682049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082P00AtanDown ^ 2)) = N3.frac (-192716503929817682049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (192716503929817682049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-192716503929817682049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G015082P00AtanDown ^ 2)) * q11EdgeS000G015082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G015082P00AtanDown ^ 2)) * q11EdgeS000G015082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G015082P00AtanDown ^ 2)) * q11EdgeS000G015082P00AtanH6)) = q11EdgeS000G015082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082P00AtanDown ^ 2) 5 0 q11EdgeS000G015082P00AtanH6 q11EdgeS000G015082P00AtanH5 q11EdgeS000G015082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_91774f559f32867f : q11EdgeS000G015082P00AtanH4 = N3.frac (13296449567225552562629495) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G015082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P00AtanH4_exact : hsum (-q11EdgeS000G015082P00AtanDown ^ 2) 4 2 = q11EdgeS000G015082P00AtanH4 := by
  have hBridge1 : q11EdgeS000G015082P00AtanDown = N3.frac (13882236993) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13882236993 : Int) * (13882236993 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (192716503929817682049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G015082P00AtanDown * q11EdgeS000G015082P00AtanDown) = N3.frac (192716503929817682049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P00AtanDown ^ 2) = (q11EdgeS000G015082P00AtanDown * q11EdgeS000G015082P00AtanDown) := pow_two q11EdgeS000G015082P00AtanDown
  have hBridge8 : (q11EdgeS000G015082P00AtanDown ^ 2) = N3.frac (192716503929817682049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082P00AtanDown ^ 2)) = N3.frac (-192716503929817682049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (192716503929817682049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082P00AtanH4 = N3.frac (13296449567225552562629495) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_91774f559f32867f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-192716503929817682049 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-192716503929817682049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G015082P00AtanDown ^ 2)) * q11EdgeS000G015082P00AtanH5) = N3.frac (-192716503929817682049) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-192716503929817682049 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13296449567225552562629495 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G015082P00AtanDown ^ 2)) * q11EdgeS000G015082P00AtanH5)) = N3.frac (13296449567225552562629495) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13296449567225552562629495 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13296449567225552562629495 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G015082P00AtanDown ^ 2)) * q11EdgeS000G015082P00AtanH5)) = q11EdgeS000G015082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082P00AtanDown ^ 2) 4 1 q11EdgeS000G015082P00AtanH5 q11EdgeS000G015082P00AtanH4 q11EdgeS000G015082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_12866563d7a3af10 : q11EdgeS000G015082P00AtanH3 = N3.frac (16074524997648051664604161808688710607594247300871) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G015082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P00AtanH3_exact : hsum (-q11EdgeS000G015082P00AtanDown ^ 2) 3 3 = q11EdgeS000G015082P00AtanH3 := by
  have hBridge1 : q11EdgeS000G015082P00AtanDown = N3.frac (13882236993) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13882236993 : Int) * (13882236993 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (192716503929817682049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G015082P00AtanDown * q11EdgeS000G015082P00AtanDown) = N3.frac (192716503929817682049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P00AtanDown ^ 2) = (q11EdgeS000G015082P00AtanDown * q11EdgeS000G015082P00AtanDown) := pow_two q11EdgeS000G015082P00AtanDown
  have hBridge8 : (q11EdgeS000G015082P00AtanDown ^ 2) = N3.frac (192716503929817682049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082P00AtanDown ^ 2)) = N3.frac (-192716503929817682049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (192716503929817682049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082P00AtanH3 = N3.frac (16074524997648051664604161808688710607594247300871) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_12866563d7a3af10
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082P00AtanH4 = N3.frac (13296449567225552562629495) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_91774f559f32867f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-192716503929817682049 : Int) * (13296449567225552562629495 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-284716141697205090910193027200372660144381695 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G015082P00AtanDown ^ 2)) * q11EdgeS000G015082P00AtanH4) = N3.frac (-284716141697205090910193027200372660144381695) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-284716141697205090910193027200372660144381695 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16074524997648051664604161808688710607594247300871 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G015082P00AtanDown ^ 2)) * q11EdgeS000G015082P00AtanH4)) = N3.frac (16074524997648051664604161808688710607594247300871) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16074524997648051664604161808688710607594247300871 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16074524997648051664604161808688710607594247300871 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G015082P00AtanDown ^ 2)) * q11EdgeS000G015082P00AtanH4)) = q11EdgeS000G015082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082P00AtanDown ^ 2) 3 2 q11EdgeS000G015082P00AtanH4 q11EdgeS000G015082P00AtanH3 q11EdgeS000G015082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_fbf7cec530659e4f : q11EdgeS000G015082P00AtanH2 = N3.frac (136031734856636197411339319249612226313536519875082215328285098759937899357) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G015082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P00AtanH2_exact : hsum (-q11EdgeS000G015082P00AtanDown ^ 2) 2 4 = q11EdgeS000G015082P00AtanH2 := by
  have hBridge1 : q11EdgeS000G015082P00AtanDown = N3.frac (13882236993) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13882236993 : Int) * (13882236993 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (192716503929817682049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G015082P00AtanDown * q11EdgeS000G015082P00AtanDown) = N3.frac (192716503929817682049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P00AtanDown ^ 2) = (q11EdgeS000G015082P00AtanDown * q11EdgeS000G015082P00AtanDown) := pow_two q11EdgeS000G015082P00AtanDown
  have hBridge8 : (q11EdgeS000G015082P00AtanDown ^ 2) = N3.frac (192716503929817682049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082P00AtanDown ^ 2)) = N3.frac (-192716503929817682049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (192716503929817682049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082P00AtanH2 = N3.frac (136031734856636197411339319249612226313536519875082215328285098759937899357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fbf7cec530659e4f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082P00AtanH3 = N3.frac (16074524997648051664604161808688710607594247300871) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_12866563d7a3af10
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-192716503929817682049 : Int) * (16074524997648051664604161808688710607594247300871 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-3097826259879193314917661518499881035948036868088889415715747918764679 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G015082P00AtanDown ^ 2)) * q11EdgeS000G015082P00AtanH3) = N3.frac (-3097826259879193314917661518499881035948036868088889415715747918764679) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-3097826259879193314917661518499881035948036868088889415715747918764679 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136031734856636197411339319249612226313536519875082215328285098759937899357 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G015082P00AtanDown ^ 2)) * q11EdgeS000G015082P00AtanH3)) = N3.frac (136031734856636197411339319249612226313536519875082215328285098759937899357) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136031734856636197411339319249612226313536519875082215328285098759937899357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136031734856636197411339319249612226313536519875082215328285098759937899357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G015082P00AtanDown ^ 2)) * q11EdgeS000G015082P00AtanH3)) = q11EdgeS000G015082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082P00AtanDown ^ 2) 2 3 q11EdgeS000G015082P00AtanH3 q11EdgeS000G015082P00AtanH2 q11EdgeS000G015082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a6606a5a1d511f68 : q11EdgeS000G015082P00AtanH1 = N3.frac (822276362148455145181989859097614163264917808949353140111818461214424969975817293287477467507954281) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G015082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P00AtanH1_exact : hsum (-q11EdgeS000G015082P00AtanDown ^ 2) 1 5 = q11EdgeS000G015082P00AtanH1 := by
  have hBridge1 : q11EdgeS000G015082P00AtanDown = N3.frac (13882236993) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13882236993 : Int) * (13882236993 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (192716503929817682049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G015082P00AtanDown * q11EdgeS000G015082P00AtanDown) = N3.frac (192716503929817682049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P00AtanDown ^ 2) = (q11EdgeS000G015082P00AtanDown * q11EdgeS000G015082P00AtanDown) := pow_two q11EdgeS000G015082P00AtanDown
  have hBridge8 : (q11EdgeS000G015082P00AtanDown ^ 2) = N3.frac (192716503929817682049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082P00AtanDown ^ 2)) = N3.frac (-192716503929817682049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (192716503929817682049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082P00AtanH1 = N3.frac (822276362148455145181989859097614163264917808949353140111818461214424969975817293287477467507954281) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a6606a5a1d511f68
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082P00AtanH2 = N3.frac (136031734856636197411339319249612226313536519875082215328285098759937899357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fbf7cec530659e4f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-192716503929817682049 : Int) * (136031734856636197411339319249612226313536519875082215328285098759937899357 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-26215560365078846697832592554466952374477385986058772597519265709874816576439490454311987542493 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G015082P00AtanDown ^ 2)) * q11EdgeS000G015082P00AtanH2) = N3.frac (-26215560365078846697832592554466952374477385986058772597519265709874816576439490454311987542493) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-26215560365078846697832592554466952374477385986058772597519265709874816576439490454311987542493 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822276362148455145181989859097614163264917808949353140111818461214424969975817293287477467507954281 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G015082P00AtanDown ^ 2)) * q11EdgeS000G015082P00AtanH2)) = N3.frac (822276362148455145181989859097614163264917808949353140111818461214424969975817293287477467507954281) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822276362148455145181989859097614163264917808949353140111818461214424969975817293287477467507954281 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822276362148455145181989859097614163264917808949353140111818461214424969975817293287477467507954281 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G015082P00AtanDown ^ 2)) * q11EdgeS000G015082P00AtanH2)) = q11EdgeS000G015082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082P00AtanDown ^ 2) 1 4 q11EdgeS000G015082P00AtanH2 q11EdgeS000G015082P00AtanH1 q11EdgeS000G015082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_03703ec5867ad8ca : q11EdgeS000G015082P00AtanH0 = N3.frac (994113380988200680703032750878177531444191645659638959118366450252285069249935092552921918050700291576304467174498022815837) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G015082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P00AtanH0_exact : hsum (-q11EdgeS000G015082P00AtanDown ^ 2) 0 6 = q11EdgeS000G015082P00AtanH0 := by
  have hBridge1 : q11EdgeS000G015082P00AtanDown = N3.frac (13882236993) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13882236993 : Int) * (13882236993 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (192716503929817682049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G015082P00AtanDown * q11EdgeS000G015082P00AtanDown) = N3.frac (192716503929817682049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P00AtanDown ^ 2) = (q11EdgeS000G015082P00AtanDown * q11EdgeS000G015082P00AtanDown) := pow_two q11EdgeS000G015082P00AtanDown
  have hBridge8 : (q11EdgeS000G015082P00AtanDown ^ 2) = N3.frac (192716503929817682049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082P00AtanDown ^ 2)) = N3.frac (-192716503929817682049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (192716503929817682049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082P00AtanH0 = N3.frac (994113380988200680703032750878177531444191645659638959118366450252285069249935092552921918050700291576304467174498022815837) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_03703ec5867ad8ca
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082P00AtanH1 = N3.frac (822276362148455145181989859097614163264917808949353140111818461214424969975817293287477467507954281) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a6606a5a1d511f68
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-192716503929817682049 : Int) * (822276362148455145181989859097614163264917808949353140111818461214424969975817293287477467507954281 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-52822075259126314496130342982040172745084579612093321437402015864265226548767379491542962152773526518254035009762133923 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G015082P00AtanDown ^ 2)) * q11EdgeS000G015082P00AtanH1) = N3.frac (-52822075259126314496130342982040172745084579612093321437402015864265226548767379491542962152773526518254035009762133923) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-52822075259126314496130342982040172745084579612093321437402015864265226548767379491542962152773526518254035009762133923 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994113380988200680703032750878177531444191645659638959118366450252285069249935092552921918050700291576304467174498022815837 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G015082P00AtanDown ^ 2)) * q11EdgeS000G015082P00AtanH1)) = N3.frac (994113380988200680703032750878177531444191645659638959118366450252285069249935092552921918050700291576304467174498022815837) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994113380988200680703032750878177531444191645659638959118366450252285069249935092552921918050700291576304467174498022815837 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994113380988200680703032750878177531444191645659638959118366450252285069249935092552921918050700291576304467174498022815837 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G015082P00AtanDown ^ 2)) * q11EdgeS000G015082P00AtanH1)) = q11EdgeS000G015082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082P00AtanDown ^ 2) 0 5 q11EdgeS000G015082P00AtanH1 q11EdgeS000G015082P00AtanH0 q11EdgeS000G015082P00AtanH1_exact hBridge33
theorem q11EdgeS000G015082P00AtanP0_exact : (q11EdgeS000G015082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G015082P00AtanP0 := by
  have hBridge1 : q11EdgeS000G015082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G015082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_bc78fc99d8becc00 : q11EdgeS000G015082P00AtanP1 = N3.frac (192716503929817682049) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G015082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P00AtanP1_exact : (q11EdgeS000G015082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G015082P00AtanP1 := by
  have hBridge1 : q11EdgeS000G015082P00AtanP1 = N3.frac (192716503929817682049) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bc78fc99d8becc00
  have hBridge2 : q11EdgeS000G015082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G015082P00AtanDown = N3.frac (13882236993) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13882236993 : Int) * (13882236993 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (192716503929817682049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G015082P00AtanDown * q11EdgeS000G015082P00AtanDown) = N3.frac (192716503929817682049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P00AtanDown ^ 2) = (q11EdgeS000G015082P00AtanDown * q11EdgeS000G015082P00AtanDown) := pow_two q11EdgeS000G015082P00AtanDown
  have hBridge10 : (q11EdgeS000G015082P00AtanDown ^ 2) = N3.frac (192716503929817682049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (192716503929817682049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (192716503929817682049 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082P00AtanP0 * (q11EdgeS000G015082P00AtanDown ^ 2)) = N3.frac (192716503929817682049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (192716503929817682049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (192716503929817682049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082P00AtanP0 * (q11EdgeS000G015082P00AtanDown ^ 2)) = q11EdgeS000G015082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P00AtanDown ^ 2) 0 q11EdgeS000G015082P00AtanP0 q11EdgeS000G015082P00AtanP1 q11EdgeS000G015082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_dd3bd5f274ef5007 : q11EdgeS000G015082P00AtanP2 = N3.frac (37139650886931434088659231144975256838401) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G015082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P00AtanP2_exact : (q11EdgeS000G015082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G015082P00AtanP2 := by
  have hBridge1 : q11EdgeS000G015082P00AtanP2 = N3.frac (37139650886931434088659231144975256838401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dd3bd5f274ef5007
  have hBridge2 : q11EdgeS000G015082P00AtanP1 = N3.frac (192716503929817682049) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bc78fc99d8becc00
  have hBridge3 : q11EdgeS000G015082P00AtanDown = N3.frac (13882236993) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13882236993 : Int) * (13882236993 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (192716503929817682049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G015082P00AtanDown * q11EdgeS000G015082P00AtanDown) = N3.frac (192716503929817682049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P00AtanDown ^ 2) = (q11EdgeS000G015082P00AtanDown * q11EdgeS000G015082P00AtanDown) := pow_two q11EdgeS000G015082P00AtanDown
  have hBridge10 : (q11EdgeS000G015082P00AtanDown ^ 2) = N3.frac (192716503929817682049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (192716503929817682049 : Int) * (192716503929817682049 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (37139650886931434088659231144975256838401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082P00AtanP1 * (q11EdgeS000G015082P00AtanDown ^ 2)) = N3.frac (37139650886931434088659231144975256838401) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37139650886931434088659231144975256838401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (37139650886931434088659231144975256838401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082P00AtanP1 * (q11EdgeS000G015082P00AtanDown ^ 2)) = q11EdgeS000G015082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P00AtanDown ^ 2) 1 q11EdgeS000G015082P00AtanP1 q11EdgeS000G015082P00AtanP2 q11EdgeS000G015082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_cbd38d09a6af45a1 : q11EdgeS000G015082P00AtanP3 = N3.frac (7157423676103378478137072015640866580890878418643453991563649) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G015082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P00AtanP3_exact : (q11EdgeS000G015082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G015082P00AtanP3 := by
  have hBridge1 : q11EdgeS000G015082P00AtanP3 = N3.frac (7157423676103378478137072015640866580890878418643453991563649) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cbd38d09a6af45a1
  have hBridge2 : q11EdgeS000G015082P00AtanP2 = N3.frac (37139650886931434088659231144975256838401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dd3bd5f274ef5007
  have hBridge3 : q11EdgeS000G015082P00AtanDown = N3.frac (13882236993) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13882236993 : Int) * (13882236993 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (192716503929817682049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G015082P00AtanDown * q11EdgeS000G015082P00AtanDown) = N3.frac (192716503929817682049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P00AtanDown ^ 2) = (q11EdgeS000G015082P00AtanDown * q11EdgeS000G015082P00AtanDown) := pow_two q11EdgeS000G015082P00AtanDown
  have hBridge10 : (q11EdgeS000G015082P00AtanDown ^ 2) = N3.frac (192716503929817682049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (37139650886931434088659231144975256838401 : Int) * (192716503929817682049 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (7157423676103378478137072015640866580890878418643453991563649 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082P00AtanP2 * (q11EdgeS000G015082P00AtanDown ^ 2)) = N3.frac (7157423676103378478137072015640866580890878418643453991563649) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7157423676103378478137072015640866580890878418643453991563649 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (7157423676103378478137072015640866580890878418643453991563649 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082P00AtanP2 * (q11EdgeS000G015082P00AtanDown ^ 2)) = q11EdgeS000G015082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P00AtanDown ^ 2) 2 q11EdgeS000G015082P00AtanP2 q11EdgeS000G015082P00AtanP3 q11EdgeS000G015082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_fba81b78ff54705f : q11EdgeS000G015082P00AtanP4 = N3.frac (1379353668003146858749114402552634636637831550920760985726072954622335914228236801) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G015082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P00AtanP4_exact : (q11EdgeS000G015082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G015082P00AtanP4 := by
  have hBridge1 : q11EdgeS000G015082P00AtanP4 = N3.frac (1379353668003146858749114402552634636637831550920760985726072954622335914228236801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fba81b78ff54705f
  have hBridge2 : q11EdgeS000G015082P00AtanP3 = N3.frac (7157423676103378478137072015640866580890878418643453991563649) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cbd38d09a6af45a1
  have hBridge3 : q11EdgeS000G015082P00AtanDown = N3.frac (13882236993) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13882236993 : Int) * (13882236993 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (192716503929817682049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G015082P00AtanDown * q11EdgeS000G015082P00AtanDown) = N3.frac (192716503929817682049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P00AtanDown ^ 2) = (q11EdgeS000G015082P00AtanDown * q11EdgeS000G015082P00AtanDown) := pow_two q11EdgeS000G015082P00AtanDown
  have hBridge10 : (q11EdgeS000G015082P00AtanDown ^ 2) = N3.frac (192716503929817682049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7157423676103378478137072015640866580890878418643453991563649 : Int) * (192716503929817682049 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1379353668003146858749114402552634636637831550920760985726072954622335914228236801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082P00AtanP3 * (q11EdgeS000G015082P00AtanDown ^ 2)) = N3.frac (1379353668003146858749114402552634636637831550920760985726072954622335914228236801) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1379353668003146858749114402552634636637831550920760985726072954622335914228236801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1379353668003146858749114402552634636637831550920760985726072954622335914228236801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082P00AtanP3 * (q11EdgeS000G015082P00AtanDown ^ 2)) = q11EdgeS000G015082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P00AtanDown ^ 2) 3 q11EdgeS000G015082P00AtanP3 q11EdgeS000G015082P00AtanP4 q11EdgeS000G015082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_bd1e5bb75aefa15d : q11EdgeS000G015082P00AtanP5 = N3.frac (265824216580336885922036192646715190022530800553095390646822387156663793011782880114171324050098885249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G015082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P00AtanP5_exact : (q11EdgeS000G015082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G015082P00AtanP5 := by
  have hBridge1 : q11EdgeS000G015082P00AtanP5 = N3.frac (265824216580336885922036192646715190022530800553095390646822387156663793011782880114171324050098885249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bd1e5bb75aefa15d
  have hBridge2 : q11EdgeS000G015082P00AtanP4 = N3.frac (1379353668003146858749114402552634636637831550920760985726072954622335914228236801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fba81b78ff54705f
  have hBridge3 : q11EdgeS000G015082P00AtanDown = N3.frac (13882236993) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13882236993 : Int) * (13882236993 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (192716503929817682049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G015082P00AtanDown * q11EdgeS000G015082P00AtanDown) = N3.frac (192716503929817682049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P00AtanDown ^ 2) = (q11EdgeS000G015082P00AtanDown * q11EdgeS000G015082P00AtanDown) := pow_two q11EdgeS000G015082P00AtanDown
  have hBridge10 : (q11EdgeS000G015082P00AtanDown ^ 2) = N3.frac (192716503929817682049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1379353668003146858749114402552634636637831550920760985726072954622335914228236801 : Int) * (192716503929817682049 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (265824216580336885922036192646715190022530800553095390646822387156663793011782880114171324050098885249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082P00AtanP4 * (q11EdgeS000G015082P00AtanDown ^ 2)) = N3.frac (265824216580336885922036192646715190022530800553095390646822387156663793011782880114171324050098885249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (265824216580336885922036192646715190022530800553095390646822387156663793011782880114171324050098885249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (265824216580336885922036192646715190022530800553095390646822387156663793011782880114171324050098885249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082P00AtanP4 * (q11EdgeS000G015082P00AtanDown ^ 2)) = q11EdgeS000G015082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P00AtanDown ^ 2) 4 q11EdgeS000G015082P00AtanP4 q11EdgeS000G015082P00AtanP5 q11EdgeS000G015082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8060e69c4a3f71e4 : q11EdgeS000G015082P00AtanP6 = N3.frac (51228713679245200110024942345871898635176563433011170565862001798158906169356630293091620446434890974113756478464018195201) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G015082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P00AtanP6_exact : (q11EdgeS000G015082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G015082P00AtanP6 := by
  have hBridge1 : q11EdgeS000G015082P00AtanP6 = N3.frac (51228713679245200110024942345871898635176563433011170565862001798158906169356630293091620446434890974113756478464018195201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8060e69c4a3f71e4
  have hBridge2 : q11EdgeS000G015082P00AtanP5 = N3.frac (265824216580336885922036192646715190022530800553095390646822387156663793011782880114171324050098885249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bd1e5bb75aefa15d
  have hBridge3 : q11EdgeS000G015082P00AtanDown = N3.frac (13882236993) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13882236993 : Int) * (13882236993 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (192716503929817682049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G015082P00AtanDown * q11EdgeS000G015082P00AtanDown) = N3.frac (192716503929817682049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P00AtanDown ^ 2) = (q11EdgeS000G015082P00AtanDown * q11EdgeS000G015082P00AtanDown) := pow_two q11EdgeS000G015082P00AtanDown
  have hBridge10 : (q11EdgeS000G015082P00AtanDown ^ 2) = N3.frac (192716503929817682049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (265824216580336885922036192646715190022530800553095390646822387156663793011782880114171324050098885249 : Int) * (192716503929817682049 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (51228713679245200110024942345871898635176563433011170565862001798158906169356630293091620446434890974113756478464018195201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082P00AtanP5 * (q11EdgeS000G015082P00AtanDown ^ 2)) = N3.frac (51228713679245200110024942345871898635176563433011170565862001798158906169356630293091620446434890974113756478464018195201) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (51228713679245200110024942345871898635176563433011170565862001798158906169356630293091620446434890974113756478464018195201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (51228713679245200110024942345871898635176563433011170565862001798158906169356630293091620446434890974113756478464018195201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082P00AtanP5 * (q11EdgeS000G015082P00AtanDown ^ 2)) = q11EdgeS000G015082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P00AtanDown ^ 2) 5 q11EdgeS000G015082P00AtanP5 q11EdgeS000G015082P00AtanP6 q11EdgeS000G015082P00AtanP5_exact hBridge19
def q11EdgeS000G015082P00AtanSeries : QI := ⟨((216889425916976492312980019917482621772476655755313309234490276115827393498286408241648712189137899797155467358995541439742554829813023130956230903156192746303 : Rat) / (5005 * 2 ^ 520)), ((216889425932600843807312108635788505111188482624047128585933952469488455877448440758954346602086649670061014401963264086491398985527333404713999581315473433793 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G015082P00AtanShifted : QI := ⟨((216889425916976492312980019917482621772476655755313309234490276115827393498286408241648712189137899797155467358995541439742554829813023130956230903156192746303 : Rat) / (5005 * 2 ^ 520)), ((216889425932600843807312108635788505111188482624047128585933952469488455877448440758954346602086649670061014401963264086491398985527333404713999581315473433793 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G015082P00AtanPositive : QI := ⟨((510560339798881811977317696765483822245558999547743085366066798819447127337491228811532395220300443326514323055177431501737345605276519809497338298862546657557702450075249923 : Rat) / (95462799072265625 * 2 ^ 520)), ((510560339799179822833568991272332923071773272249335335274180802678904222890206725953377425880838390432400574019280065412219795408667026830637384562614639690264818243856388861 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G015082P00AtanValue : QI := ⟨((214153415847 : Rat) / 137438953472), ((856613663389 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_fc65763ff8ada47d : q11EdgeS000G015082P00AtanSeries.lo = N3.frac (216889425916976492312980019917482621772476655755313309234490276115827393498286408241648712189137899797155467358995541439742554829813023130956230903156192746303) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G015082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_847675c7338ec0e9 : q11EdgeS000G015082P00AtanSeries.hi = N3.frac (216889425932600843807312108635788505111188482624047128585933952469488455877448440758954346602086649670061014401963264086491398985527333404713999581315473433793) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G015082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P00AtanSeries_exact : atser q11EdgeS000G015082P00AtanRatio = q11EdgeS000G015082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G015082P00AtanRatio q11EdgeS000G015082P00AtanDown q11EdgeS000G015082P00AtanUp q11EdgeS000G015082P00AtanH0 q11EdgeS000G015082P00AtanP6 q11EdgeS000G015082P00AtanSeries
    q11EdgeS000G015082P00AtanDown_exact q11EdgeS000G015082P00AtanUp_exact q11EdgeS000G015082P00AtanH0_exact q11EdgeS000G015082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082P00AtanDown = N3.frac (13882236993) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G015082P00AtanUp = N3.frac (6941118497) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G015082P00AtanH0 = N3.frac (994113380988200680703032750878177531444191645659638959118366450252285069249935092552921918050700291576304467174498022815837) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_03703ec5867ad8ca
  have hBridge7 : q11EdgeS000G015082P00AtanP6 = N3.frac (51228713679245200110024942345871898635176563433011170565862001798158906169356630293091620446434890974113756478464018195201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8060e69c4a3f71e4
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (13882236993 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13882236993 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G015082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (13882236993 : Int) * (994113380988200680703032750878177531444191645659638959118366450252285069249935092552921918050700291576304467174498022815837 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (13800517552790702386163422501531589363435977978357787845297001401422365971123015704687051461003946037276460156440970638539370427658141 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G015082P00AtanDown * q11EdgeS000G015082P00AtanH0) = N3.frac (13800517552790702386163422501531589363435977978357787845297001401422365971123015704687051461003946037276460156440970638539370427658141) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (13882236993 : Int) * (51228713679245200110024942345871898635176563433011170565862001798158906169356630293091620446434890974113756478464018195201 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (711169144141822853285075924786555072072394299976358749411642224295434086516658536064580925699813618446763795575526601208844417270593 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G015082P00AtanDown * q11EdgeS000G015082P00AtanP6) = N3.frac (711169144141822853285075924786555072072394299976358749411642224295434086516658536064580925699813618446763795575526601208844417270593) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (711169144141822853285075924786555072072394299976358749411642224295434086516658536064580925699813618446763795575526601208844417270593 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (711169144141822853285075924786555072072394299976358749411642224295434086516658536064580925699813618446763795575526601208844417270593 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G015082P00AtanDown * q11EdgeS000G015082P00AtanP6) / (13 : Rat)) = N3.frac (711169144141822853285075924786555072072394299976358749411642224295434086516658536064580925699813618446763795575526601208844417270593) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((13800517552790702386163422501531589363435977978357787845297001401422365971123015704687051461003946037276460156440970638539370427658141 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (711169144141822853285075924786555072072394299976358749411642224295434086516658536064580925699813618446763795575526601208844417270593 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (216889425916976492312980019917482621772476655755313309234490276115827393498286408241648712189137899797155467358995541439742554829813023130956230903156192746303 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G015082P00AtanDown * q11EdgeS000G015082P00AtanH0) - ((q11EdgeS000G015082P00AtanDown * q11EdgeS000G015082P00AtanP6) / (13 : Rat))) = N3.frac (216889425916976492312980019917482621772476655755313309234490276115827393498286408241648712189137899797155467358995541439742554829813023130956230903156192746303) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((13800517552790702386163422501531589363435977978357787845297001401422365971123015704687051461003946037276460156440970638539370427658141 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (711169144141822853285075924786555072072394299976358749411642224295434086516658536064580925699813618446763795575526601208844417270593 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (216889425916976492312980567517723610976073685263775394881895771859438375294523455206161419673384517624228237086308330296228758837935616286439161713357491102913 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G015082P00AtanDown * q11EdgeS000G015082P00AtanH0) + ((q11EdgeS000G015082P00AtanDown * q11EdgeS000G015082P00AtanP6) / (13 : Rat))) = N3.frac (216889425916976492312980567517723610976073685263775394881895771859438375294523455206161419673384517624228237086308330296228758837935616286439161713357491102913) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((6941118497 : Int) * 1099511627776 - (13882236993 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G015082P00AtanUp - q11EdgeS000G015082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((216889425916976492312980567517723610976073685263775394881895771859438375294523455206161419673384517624228237086308330296228758837935616286439161713357491102913 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (216889425932600843807312108635788505111188482624047128585933952469488455877448440758954346602086649670061014401963264086491398985527333404713999581315473433793 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G015082P00AtanDown * q11EdgeS000G015082P00AtanH0) + ((q11EdgeS000G015082P00AtanDown * q11EdgeS000G015082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G015082P00AtanUp - q11EdgeS000G015082P00AtanDown)) = N3.frac (216889425932600843807312108635788505111188482624047128585933952469488455877448440758954346602086649670061014401963264086491398985527333404713999581315473433793) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G015082P00AtanSeries.lo = N3.frac (216889425916976492312980019917482621772476655755313309234490276115827393498286408241648712189137899797155467358995541439742554829813023130956230903156192746303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fc65763ff8ada47d
  have hBridge52 : q11EdgeS000G015082P00AtanSeries.hi = N3.frac (216889425932600843807312108635788505111188482624047128585933952469488455877448440758954346602086649670061014401963264086491398985527333404713999581315473433793) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_847675c7338ec0e9
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (216889425916976492312980019917482621772476655755313309234490276115827393498286408241648712189137899797155467358995541439742554829813023130956230903156192746303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (216889425916976492312980019917482621772476655755313309234490276115827393498286408241648712189137899797155467358995541439742554829813023130956230903156192746303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G015082P00AtanDown * q11EdgeS000G015082P00AtanH0) - ((q11EdgeS000G015082P00AtanDown * q11EdgeS000G015082P00AtanP6) / (13 : Rat))) = q11EdgeS000G015082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (216889425932600843807312108635788505111188482624047128585933952469488455877448440758954346602086649670061014401963264086491398985527333404713999581315473433793 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (216889425932600843807312108635788505111188482624047128585933952469488455877448440758954346602086649670061014401963264086491398985527333404713999581315473433793 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G015082P00AtanDown * q11EdgeS000G015082P00AtanH0) + ((q11EdgeS000G015082P00AtanDown * q11EdgeS000G015082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G015082P00AtanUp - q11EdgeS000G015082P00AtanDown)) = q11EdgeS000G015082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2c5e529125b67bc8 : q11EdgeS000G015082P00AtanShifted.lo = N3.frac (216889425916976492312980019917482621772476655755313309234490276115827393498286408241648712189137899797155467358995541439742554829813023130956230903156192746303) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G015082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_49404565e6fe7441 : q11EdgeS000G015082P00AtanShifted.hi = N3.frac (216889425932600843807312108635788505111188482624047128585933952469488455877448440758954346602086649670061014401963264086491398985527333404713999581315473433793) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G015082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P00AtanShifted_exact : atanS q11EdgeS000G015082P00AtanReduced = q11EdgeS000G015082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G015082P00AtanReduced q11EdgeS000G015082P00AtanRatio q11EdgeS000G015082P00AtanIndex q11EdgeS000G015082P00AtanSeries q11EdgeS000G015082P00AtanShifted
    q11EdgeS000G015082P00AtanIndex_exact q11EdgeS000G015082P00AtanRatio_exact q11EdgeS000G015082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082P00AtanSeries.lo = N3.frac (216889425916976492312980019917482621772476655755313309234490276115827393498286408241648712189137899797155467358995541439742554829813023130956230903156192746303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fc65763ff8ada47d
  have hBridge5 : q11EdgeS000G015082P00AtanSeries.hi = N3.frac (216889425932600843807312108635788505111188482624047128585933952469488455877448440758954346602086649670061014401963264086491398985527333404713999581315473433793) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_847675c7338ec0e9
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (216889425916976492312980019917482621772476655755313309234490276115827393498286408241648712189137899797155467358995541439742554829813023130956230903156192746303 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (216889425916976492312980019917482621772476655755313309234490276115827393498286408241648712189137899797155467358995541439742554829813023130956230903156192746303 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G015082P00AtanSeries.lo) = N3.frac (216889425916976492312980019917482621772476655755313309234490276115827393498286408241648712189137899797155467358995541439742554829813023130956230903156192746303) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (216889425932600843807312108635788505111188482624047128585933952469488455877448440758954346602086649670061014401963264086491398985527333404713999581315473433793 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (216889425932600843807312108635788505111188482624047128585933952469488455877448440758954346602086649670061014401963264086491398985527333404713999581315473433793 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G015082P00AtanSeries.hi) = N3.frac (216889425932600843807312108635788505111188482624047128585933952469488455877448440758954346602086649670061014401963264086491398985527333404713999581315473433793) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G015082P00AtanShifted.lo = N3.frac (216889425916976492312980019917482621772476655755313309234490276115827393498286408241648712189137899797155467358995541439742554829813023130956230903156192746303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2c5e529125b67bc8
  have hBridge17 : q11EdgeS000G015082P00AtanShifted.hi = N3.frac (216889425932600843807312108635788505111188482624047128585933952469488455877448440758954346602086649670061014401963264086491398985527333404713999581315473433793) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_49404565e6fe7441
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (216889425916976492312980019917482621772476655755313309234490276115827393498286408241648712189137899797155467358995541439742554829813023130956230903156192746303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (216889425916976492312980019917482621772476655755313309234490276115827393498286408241648712189137899797155467358995541439742554829813023130956230903156192746303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G015082P00AtanSeries.lo) = q11EdgeS000G015082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (216889425932600843807312108635788505111188482624047128585933952469488455877448440758954346602086649670061014401963264086491398985527333404713999581315473433793 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (216889425932600843807312108635788505111188482624047128585933952469488455877448440758954346602086649670061014401963264086491398985527333404713999581315473433793 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G015082P00AtanSeries.hi) = q11EdgeS000G015082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G015082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_7000da1b75db7841 : q11EdgeS000G015082P00AtanPositive.lo = N3.frac (510560339798881811977317696765483822245558999547743085366066798819447127337491228811532395220300443326514323055177431501737345605276519809497338298862546657557702450075249923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G015082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9da46217351285b4 : q11EdgeS000G015082P00AtanPositive.hi = N3.frac (510560339799179822833568991272332923071773272249335335274180802678904222890206725953377425880838390432400574019280065412219795408667026830637384562614639690264818243856388861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G015082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P00AtanPositive_exact : atanP q11EdgeS000G015082P00AtanMagnitude = q11EdgeS000G015082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G015082P00AtanMagnitude q11EdgeS000G015082P00AtanReduced q11EdgeS000G015082P00AtanShifted q11EdgeS000G015082P00AtanPositive
    q11EdgeS000G015082P00AtanReduced_exact q11EdgeS000G015082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082P00AtanMagnitude = N3.frac (10781717166244263392079) (136128030950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (136128030950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136128030949999999999 rfl
  have hInt7 : (1 : Int) * 136128030950000000000 < (10781717166244263392079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10645589135294263392078 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G015082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G015082P00AtanShifted.lo = N3.frac (216889425916976492312980019917482621772476655755313309234490276115827393498286408241648712189137899797155467358995541439742554829813023130956230903156192746303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2c5e529125b67bc8
  have hBridge24 : q11EdgeS000G015082P00AtanShifted.hi = N3.frac (216889425932600843807312108635788505111188482624047128585933952469488455877448440758954346602086649670061014401963264086491398985527333404713999581315473433793) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_49404565e6fe7441
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (216889425932600843807312108635788505111188482624047128585933952469488455877448440758954346602086649670061014401963264086491398985527333404713999581315473433793 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (510560339798881811977317696765483822245558999547743085366066798819447127337491228811532395220300443326514323055177431501737345605276519809497338298862546657557702450075249923 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G015082P00AtanShifted.hi) = N3.frac (510560339798881811977317696765483822245558999547743085366066798819447127337491228811532395220300443326514323055177431501737345605276519809497338298862546657557702450075249923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (216889425916976492312980019917482621772476655755313309234490276115827393498286408241648712189137899797155467358995541439742554829813023130956230903156192746303 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (510560339799179822833568991272332923071773272249335335274180802678904222890206725953377425880838390432400574019280065412219795408667026830637384562614639690264818243856388861 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G015082P00AtanShifted.lo) = N3.frac (510560339799179822833568991272332923071773272249335335274180802678904222890206725953377425880838390432400574019280065412219795408667026830637384562614639690264818243856388861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G015082P00AtanPositive.lo = N3.frac (510560339798881811977317696765483822245558999547743085366066798819447127337491228811532395220300443326514323055177431501737345605276519809497338298862546657557702450075249923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7000da1b75db7841
  have hBridge46 : q11EdgeS000G015082P00AtanPositive.hi = N3.frac (510560339799179822833568991272332923071773272249335335274180802678904222890206725953377425880838390432400574019280065412219795408667026830637384562614639690264818243856388861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9da46217351285b4
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (510560339798881811977317696765483822245558999547743085366066798819447127337491228811532395220300443326514323055177431501737345605276519809497338298862546657557702450075249923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (510560339798881811977317696765483822245558999547743085366066798819447127337491228811532395220300443326514323055177431501737345605276519809497338298862546657557702450075249923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G015082P00AtanShifted.hi) = q11EdgeS000G015082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (510560339799179822833568991272332923071773272249335335274180802678904222890206725953377425880838390432400574019280065412219795408667026830637384562614639690264818243856388861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (510560339799179822833568991272332923071773272249335335274180802678904222890206725953377425880838390432400574019280065412219795408667026830637384562614639690264818243856388861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G015082P00AtanShifted.lo) = q11EdgeS000G015082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G015082P00AtanValue_exact : atanI q11EdgeS000G015082P00AtanArgument = q11EdgeS000G015082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G015082P00AtanArgument q11EdgeS000G015082P00AtanMagnitude q11EdgeS000G015082P00AtanPositive q11EdgeS000G015082P00AtanValue
    q11EdgeS000G015082P00AtanMagnitude_exact q11EdgeS000G015082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082P00AtanArgument = N3.frac (10781717166244263392079) (136128030950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (136128030950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136128030949999999999 rfl
  have hInt7 : (0 : Int) * 136128030950000000000 ≤ (10781717166244263392079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10781717166244263392079 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G015082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G015082P00AtanPositive.lo = N3.frac (510560339798881811977317696765483822245558999547743085366066798819447127337491228811532395220300443326514323055177431501737345605276519809497338298862546657557702450075249923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7000da1b75db7841
  have hBridge10 : q11EdgeS000G015082P00AtanPositive.hi = N3.frac (510560339799179822833568991272332923071773272249335335274180802678904222890206725953377425880838390432400574019280065412219795408667026830637384562614639690264818243856388861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9da46217351285b4
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1713227326776 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (510560339798881811977317696765483822245558999547743085366066798819447127337491228811532395220300443326514323055177431501737345605276519809497338298862546657557702450075249923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 112986937806013679199235842059638286884583532043520869706188932031726262639908837858683479297019870148822705701919547946652756118438476863939974149046695928901416527748661248 rfl
  have hInt13 : (510560339798881811977317696765483822245558999547743085366066798819447127337491228811532395220300443326514323055177431501737345605276519809497338298862546657557702450075249923 : Int) * 1099511627776 < ((1713227326776 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 214679462044390121989084446592804388252302336765389915721088533914696730380199085085131856944803135981981051379249215161369891261804650980698211462649841671098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G015082P00AtanPositive.lo) = N3.frac (1713227326776) 1099511627776 := root129_rdn_cert (1713227326776 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1713227326778 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (510560339799179822833568991272332923071773272249335335274180802678904222890206725953377425880838390432400574019280065412219795408667026830637384562614639690264818243856388861 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 112986939607390246543737583639997081639353466731224897971328928884689949070906140419574853265576892656555302664325437644737647337844459737312624256139452607319828135344603135 rfl
  have hInt17 : (510560339799179822833568991272332923071773272249335335274180802678904222890206725953377425880838390432400574019280065412219795408667026830637384562614639690264818243856388861 : Int) * 1099511627776 ≤ (1713227326778 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 214679460243013554644582705012445593497532402077685887455948537061733043949201782524240482976246113474248454416843325463285000042398668107325561355557084992680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G015082P00AtanPositive.hi) = N3.frac (1713227326778) 1099511627776 := root129_rup_cert (1713227326778 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G015082P00AtanValue.lo = N3.frac (214153415847) (137438953472) := rfl
  have hBridge20 : q11EdgeS000G015082P00AtanValue.hi = N3.frac (856613663389) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1713227326776 : Int) * 137438953472 = (214153415847 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G015082P00AtanPositive.lo) = q11EdgeS000G015082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1713227326778 : Int) * 549755813888 = (856613663389 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G015082P00AtanPositive.hi) = q11EdgeS000G015082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G015082P00 : EV := ⟨⟨((-62813072507 : Rat) / 137438953472), ((-502504580053 : Rat) / 1099511627776)⟩, ⟨((844812282943 : Rat) / 1099511627776), ((13200191921 : Rat) / 17179869184)⟩, ⟨((214153415847 : Rat) / 137438953472), ((856613663389 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G015082P00AtU_exact : edge q11EdgeS000G015082P00U q11EdgeS000G015082Y = q11EdgeS000G015082P00 := by
  refine q11Edge082_exact q11EdgeS000G015082P00U q11EdgeS000G015082Y q11EdgeS000G015082P00LogArgument q11EdgeS000G015082P00AtanArgument q11EdgeS000G015082P00LogValue q11EdgeS000G015082P00AtanValue q11EdgeS000G015082P00
    q11EdgeS000G015082P00LogArgument_exact q11EdgeS000G015082P00AtanArgument_exact q11EdgeS000G015082P00LogValue_exact q11EdgeS000G015082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082P00U = N3.frac (10781717166244263392079) (5000706731023829605000) := rfl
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
  have hInt18 : (0 : Int) * 5000706731023829605000 ≤ (10781717166244263392079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10781717166244263392079 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G015082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000141346204765921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000141346204765920 rfl
  have hInt22 : (0 : Int) * 1000141346204765921 ≤ (27225606190000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27225606190000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G015082P00LogValue.lo = N3.frac (844812282943) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G015082P00LogValue.hi = N3.frac (13200191921) (8589934592) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (844812282943 : Int) * (1099511627776 : Int) = (844812282943 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P00LogValue.lo) = N3.frac (844812282943) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (13200191921 : Int) * (17179869184 : Int) = (13200191921 : Int) * 2 * 8589934592 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P00LogValue.hi) = N3.frac (13200191921) (17179869184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G015082P00AtanValue.lo = N3.frac (214153415847) (137438953472) := rfl
  have hBridge37 : q11EdgeS000G015082P00AtanValue.hi = N3.frac (856613663389) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((844812282943 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-254699344833 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P00LogValue.lo) - (1 : Rat)) = N3.frac (-254699344833) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (50443442182187254018704670720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10781717166244263392079 : Int) * (-254699344833 : Int) * (50443442182187254018704670720000 : Int) = (-25193544022175442469790894511723 : Int) * 5000706731023829605000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G015082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P00LogValue.lo) - (1 : Rat))) = N3.frac (-25193544022175442469790894511723) (50443442182187254018704670720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000141346204765921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1073893593331720837507579904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (27225606190000000 : Int) * (214153415847 : Int) * (1073893593331720837507579904 : Int) = (45550441906982244476015625 : Int) * 1000141346204765921 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS000G015082Y * q11EdgeS000G015082P00AtanValue.lo) = N3.frac (45550441906982244476015625) (1073893593331720837507579904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (50443442182187254018704670720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1073893593331720837507579904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (422948861373723899079908392960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-25193544022175442469790894511723 : Int) * 1073893593331720837507579904 + (45550441906982244476015625 : Int) * 50443442182187254018704670720000) * (422948861373723899079908392960000 : Int) = (-193298310450259549037692884752139 : Int) * 50443442182187254018704670720000 * 1073893593331720837507579904 := rfl
  have hBridge57 : ((q11EdgeS000G015082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082P00AtanValue.lo)) = N3.frac (-193298310450259549037692884752139) (422948861373723899079908392960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((13200191921 : Int) * 1 - (1 : Int) * 17179869184) * (17179869184 : Int) = (-3979677263 : Int) * 17179869184 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P00LogValue.hi) - (1 : Rat)) = N3.frac (-3979677263) (17179869184) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (85911487466537667000606392320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10781717166244263392079 : Int) * (-3979677263 : Int) * (85911487466537667000606392320000 : Int) = (-42907754662599086125640050599777 : Int) * 5000706731023829605000 * 17179869184 := rfl
  have hBridge67 : (q11EdgeS000G015082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P00LogValue.hi) - (1 : Rat))) = N3.frac (-42907754662599086125640050599777) (85911487466537667000606392320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000141346204765921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4295574373326883350030319616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (27225606190000000 : Int) * (856613663389 : Int) * (4295574373326883350030319616 : Int) = (182201767628141677952421875 : Int) * 1000141346204765921 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G015082Y * q11EdgeS000G015082P00AtanValue.hi) = N3.frac (182201767628141677952421875) (4295574373326883350030319616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (85911487466537667000606392320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4295574373326883350030319616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (6608575958964435923123568640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-42907754662599086125640050599777 : Int) * 4295574373326883350030319616 + (182201767628141677952421875 : Int) * 85911487466537667000606392320000) * (6608575958964435923123568640000 : Int) = (-3020286100772019428199354853829 : Int) * 85911487466537667000606392320000 * 4295574373326883350030319616 := rfl
  have hBridge77 : ((q11EdgeS000G015082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082P00AtanValue.hi)) = N3.frac (-3020286100772019428199354853829) (6608575958964435923123568640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (422948861373723899079908392960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-502504580056 : Int) * 422948861373723899079908392960000 ≤ (-193298310450259549037692884752139 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 251018935918893697917104617947136 rfl
  have hInt80 : (-193298310450259549037692884752139 : Int) * 1099511627776 < ((-502504580056 : Int)+1) * 422948861373723899079908392960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 171929925454830201162803775012863 rfl
  have hBridge81 : (rdn ((q11EdgeS000G015082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082P00AtanValue.lo))) = N3.frac (-502504580056) 1099511627776 := root129_rdn_cert (-502504580056 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (6608575958964435923123568640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-502504580053 : Int)-1) * 6608575958964435923123568640000 < (-3020286100772019428199354853829 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5313158496031275426473570205695 rfl
  have hInt84 : (-3020286100772019428199354853829 : Int) * 1099511627776 ≤ (-502504580053 : Int) * 6608575958964435923123568640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1295417462933160496649998434304 rfl
  have hBridge85 : (rup ((q11EdgeS000G015082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082P00AtanValue.hi))) = N3.frac (-502504580053) 1099511627776 := root129_rup_cert (-502504580053 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G015082P00.g.lo = N3.frac (-62813072507) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-502504580056 : Int) * 137438953472 = (-62813072507 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G015082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082P00AtanValue.lo))) = q11EdgeS000G015082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G015082P00.g.hi = N3.frac (-502504580053) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-502504580053 : Int) * 1099511627776 = (-502504580053 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G015082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082P00AtanValue.hi))) = q11EdgeS000G015082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G015082P00.l.lo = N3.frac (844812282943) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (844812282943 : Int) * 1099511627776 = (844812282943 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P00LogValue.lo) = q11EdgeS000G015082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G015082P00.l.hi = N3.frac (13200191921) (17179869184) := rfl
  have hInt102 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (13200191921 : Int) * 17179869184 = (13200191921 : Int) * 17179869184 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P00LogValue.hi) = q11EdgeS000G015082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G015082P00.a.lo = N3.frac (214153415847) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (214153415847 : Int) * 137438953472 = (214153415847 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS000G015082P00AtanValue.lo = q11EdgeS000G015082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G015082P00.a.hi = N3.frac (856613663389) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (856613663389 : Int) * 549755813888 = (856613663389 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G015082P00AtanValue.hi = q11EdgeS000G015082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G015082P00_exact : edge (q11EdgeS000G015082X - pinnedEdge 0) q11EdgeS000G015082Y = q11EdgeS000G015082P00 := by
  rw [q11EdgeS000G015082P00U_exact]
  exact q11EdgeS000G015082P00AtU_exact

end Li2Lean.P0.Q11Data
end
