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
def q11EdgeS000G015082F03U : Rat := ((29534367407583624410829 : Rat) / 5000706731023829605000)
def q11EdgeS000G015082F03LogArgument : Rat := ((872297389006948183361478308353721497372467241 : Rat) / 25007067809707036093241710360074456025000000)
def q11EdgeS000G015082F03AtanArgument : Rat := ((29534367407583624410829 : Rat) / 136128030950000000000)
theorem q11EdgeS000G015082F03U_exact : q11EdgeS000G015082X + frequencyEdge 3 = q11EdgeS000G015082F03U := by
  have hBridge1 : q11EdgeS000G015082X = N3.frac (12031893849000220793329) (5000706731023829605000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031893849000220793329 : Int) * 2 + (7 : Int) * 5000706731023829605000) * (5000706731023829605000 : Int) = (29534367407583624410829 : Int) * 5000706731023829605000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G015082X + frequencyEdge 3) = N3.frac (29534367407583624410829) (5000706731023829605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G015082F03U = N3.frac (29534367407583624410829) (5000706731023829605000) := rfl
  have hInt9 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29534367407583624410829 : Int) * 5000706731023829605000 = (29534367407583624410829 : Int) * 5000706731023829605000 := rfl
  have hBridge12 : (q11EdgeS000G015082X + frequencyEdge 3) = q11EdgeS000G015082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G015082F03LogArgument_exact : q11EdgeS000G015082F03U ^ 2 + q11EdgeS000G015082Y ^ 2 = q11EdgeS000G015082F03LogArgument := by
  have hBridge1 : q11EdgeS000G015082F03U = N3.frac (29534367407583624410829) (5000706731023829605000) := rfl
  have hInt2 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29534367407583624410829 : Int) * (29534367407583624410829 : Int) * (25007067809707036093241710360074456025000000 : Int) = (872278858166137859203575808353721497372467241 : Int) * 5000706731023829605000 * 5000706731023829605000 := rfl
  have hBridge6 : (q11EdgeS000G015082F03U * q11EdgeS000G015082F03U) = N3.frac (872278858166137859203575808353721497372467241) (25007067809707036093241710360074456025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082F03U ^ 2) = (q11EdgeS000G015082F03U * q11EdgeS000G015082F03U) := pow_two q11EdgeS000G015082F03U
  have hBridge8 : (q11EdgeS000G015082F03U ^ 2) = N3.frac (872278858166137859203575808353721497372467241) (25007067809707036093241710360074456025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((872278858166137859203575808353721497372467241 : Int) * 1000282712388281443729668414402978241 + (741233632412966316100000000000000 : Int) * 25007067809707036093241710360074456025000000) * (25007067809707036093241710360074456025000000 : Int) = (872297389006948183361478308353721497372467241 : Int) * 25007067809707036093241710360074456025000000 * 1000282712388281443729668414402978241 := rfl
  have hBridge21 : ((q11EdgeS000G015082F03U ^ 2) + (q11EdgeS000G015082Y ^ 2)) = N3.frac (872297389006948183361478308353721497372467241) (25007067809707036093241710360074456025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G015082F03LogArgument = N3.frac (872297389006948183361478308353721497372467241) (25007067809707036093241710360074456025000000) := rfl
  have hInt23 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (872297389006948183361478308353721497372467241 : Int) * 25007067809707036093241710360074456025000000 = (872297389006948183361478308353721497372467241 : Int) * 25007067809707036093241710360074456025000000 := rfl
  have hBridge26 : ((q11EdgeS000G015082F03U ^ 2) + (q11EdgeS000G015082Y ^ 2)) = q11EdgeS000G015082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G015082F03AtanArgument_exact : q11EdgeS000G015082F03U / q11EdgeS000G015082Y = q11EdgeS000G015082F03AtanArgument := by
  have hBridge1 : q11EdgeS000G015082F03U = N3.frac (29534367407583624410829) (5000706731023829605000) := rfl
  have hBridge2 : q11EdgeS000G015082Y = N3.frac (27225606190000000) (1000141346204765921) := rfl
  have hInt3 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000141346204765921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (136128030950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (27225606190000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29534367407583624410829 : Int) * 1000141346204765921 * (136128030950000000000 : Int) = (29534367407583624410829 : Int) * 5000706731023829605000 * (27225606190000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G015082F03U / q11EdgeS000G015082Y) = N3.frac (29534367407583624410829) (136128030950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G015082F03AtanArgument = N3.frac (29534367407583624410829) (136128030950000000000) := rfl
  have hInt10 : (136128030950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (136128030950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (29534367407583624410829 : Int) * 136128030950000000000 = (29534367407583624410829 : Int) * 136128030950000000000 := rfl
  have hBridge13 : (q11EdgeS000G015082F03U / q11EdgeS000G015082Y) = q11EdgeS000G015082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G015082F03LogK : Int := 5
def q11EdgeS000G015082F03LogDown : Rat := ((599268780599 : Rat) / 549755813888)
def q11EdgeS000G015082F03LogUp : Rat := ((1198537561199 : Rat) / 1099511627776)
def q11EdgeS000G015082F03LogY : Rat := ((49512966711 : Rat) / 1149024594487)
theorem q11EdgeS000G015082F03LogK_exact : logRed q11EdgeS000G015082F03LogArgument = q11EdgeS000G015082F03LogK := by
  have hBridge1 : q11EdgeS000G015082F03LogArgument = N3.frac (872297389006948183361478308353721497372467241) (25007067809707036093241710360074456025000000) := rfl
  have hInt2 : (25007067809707036093241710360074456025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (844732364075592262099626537928982407686361 : Int) * 872297389006948183361478308353721497372467241 + (-29465983025278098516846428781477220283661003 : Int) * 25007067809707036093241710360074456025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G015082F03LogArgument.num = (872297389006948183361478308353721497372467241 : Int) ∧ q11EdgeS000G015082F03LogArgument.den = (25007067809707036093241710360074456025000000 : Nat) := N3.canonical hInt2 (844732364075592262099626537928982407686361) (-29465983025278098516846428781477220283661003) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 872297389006948183361478308353721497372467241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (872297389006948183361478308353721497372467241 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 872297389006948183361478308353721497372467241 = 149 := N3.log2 hInt5 hInt6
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
  have hInt21 : (872297389006948183361478308353721497372467241 : Int) * 1 * (800226169910625154983734731522382592800000000 : Int) = (872297389006948183361478308353721497372467241 : Int) * 25007067809707036093241710360074456025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS000G015082F03LogArgument / pow2z (5 : Int)) = N3.frac (872297389006948183361478308353721497372467241) (800226169910625154983734731522382592800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (800226169910625154983734731522382592800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 800226169910625154983734731522382592799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (872297389006948183361478308353721497372467241 : Int) * 3 ≤ (4 : Int) * 800226169910625154983734731522382592800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 584012512621656069850504001028365879082598277 rfl
  have hBridge42 : (q11EdgeS000G015082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (800226169910625154983734731522382592800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 800226169910625154983734731522382592799999999 rfl
  have hInt45 : (2 : Int) * 800226169910625154983734731522382592800000000 ≤ (872297389006948183361478308353721497372467241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1016439827199594240116965462016399306517401723 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G015082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS000G015082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G015082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 872297389006948183361478308353721497372467241 : Int) - (Nat.log2 25007067809707036093241710360074456025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G015082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS000G015082F03LogDown_exact : rdn (q11EdgeS000G015082F03LogArgument / pow2z q11EdgeS000G015082F03LogK) = q11EdgeS000G015082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G015082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G015082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G015082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082F03LogArgument = N3.frac (872297389006948183361478308353721497372467241) (25007067809707036093241710360074456025000000) := rfl
  have hInt10 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (800226169910625154983734731522382592800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (872297389006948183361478308353721497372467241 : Int) * 1 * (800226169910625154983734731522382592800000000 : Int) = (872297389006948183361478308353721497372467241 : Int) * 25007067809707036093241710360074456025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082F03LogArgument / pow2z q11EdgeS000G015082F03LogK) = N3.frac (872297389006948183361478308353721497372467241) (800226169910625154983734731522382592800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (800226169910625154983734731522382592800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1198537561198 : Int) * 800226169910625154983734731522382592800000000 ≤ (872297389006948183361478308353721497372467241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 287242380108933755109455838565648942745686016 rfl
  have hInt18 : (872297389006948183361478308353721497372467241 : Int) * 1099511627776 < ((1198537561198 : Int)+1) * 800226169910625154983734731522382592800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 512983789801691399874278892956733650054313983 rfl
  have hBridge19 : (rdn (q11EdgeS000G015082F03LogArgument / pow2z q11EdgeS000G015082F03LogK)) = N3.frac (1198537561198) 1099511627776 := root129_rdn_cert (1198537561198 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G015082F03LogDown = N3.frac (599268780599) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1198537561198 : Int) * 549755813888 = (599268780599 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G015082F03LogArgument / pow2z q11EdgeS000G015082F03LogK)) = q11EdgeS000G015082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G015082F03LogUp_exact : rup (q11EdgeS000G015082F03LogArgument / pow2z q11EdgeS000G015082F03LogK) = q11EdgeS000G015082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G015082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G015082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G015082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082F03LogArgument = N3.frac (872297389006948183361478308353721497372467241) (25007067809707036093241710360074456025000000) := rfl
  have hInt10 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (800226169910625154983734731522382592800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (872297389006948183361478308353721497372467241 : Int) * 1 * (800226169910625154983734731522382592800000000 : Int) = (872297389006948183361478308353721497372467241 : Int) * 25007067809707036093241710360074456025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082F03LogArgument / pow2z q11EdgeS000G015082F03LogK) = N3.frac (872297389006948183361478308353721497372467241) (800226169910625154983734731522382592800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (800226169910625154983734731522382592800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1198537561199 : Int)-1) * 800226169910625154983734731522382592800000000 < (872297389006948183361478308353721497372467241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 287242380108933755109455838565648942745686015 rfl
  have hInt18 : (872297389006948183361478308353721497372467241 : Int) * 1099511627776 ≤ (1198537561199 : Int) * 800226169910625154983734731522382592800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 512983789801691399874278892956733650054313984 rfl
  have hBridge19 : (rup (q11EdgeS000G015082F03LogArgument / pow2z q11EdgeS000G015082F03LogK)) = N3.frac (1198537561199) 1099511627776 := root129_rup_cert (1198537561199 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G015082F03LogUp = N3.frac (1198537561199) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1198537561199 : Int) * 1099511627776 = (1198537561199 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G015082F03LogArgument / pow2z q11EdgeS000G015082F03LogK)) = q11EdgeS000G015082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G015082F03LogY_exact : logCoordinate q11EdgeS000G015082F03LogDown = q11EdgeS000G015082F03LogY := by
  have hBridge1 : q11EdgeS000G015082F03LogDown = N3.frac (599268780599) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((599268780599 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (49512966711 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G015082F03LogDown - (1 : Rat)) = N3.frac (49512966711) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((599268780599 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1149024594487 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G015082F03LogDown + (1 : Rat)) = N3.frac (1149024594487) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1149024594487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1149024594487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (49512966711 : Int) * 549755813888 * (1149024594487 : Int) = (49512966711 : Int) * 549755813888 * (1149024594487 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G015082F03LogDown - (1 : Rat)) / (q11EdgeS000G015082F03LogDown + (1 : Rat))) = N3.frac (49512966711) (1149024594487) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G015082F03LogDown = ((q11EdgeS000G015082F03LogDown - (1 : Rat)) / (q11EdgeS000G015082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G015082F03LogDown = N3.frac (49512966711) (1149024594487) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G015082F03LogY = N3.frac (49512966711) (1149024594487) := rfl
  have hInt23 : (1149024594487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1149024594487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49512966711 : Int) * 1149024594487 = (49512966711 : Int) * 1149024594487 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G015082F03LogDown = q11EdgeS000G015082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G015082F03LogH0 : Rat := ((220762326013119224507212433112976929825059972595336825852205330029865379578752505209893776513422778944841784252411417188564 : Rat) / 220625616682174080000077905958260833933822754093238962437838557264922013339540750620193068576887837183131753655458999126695)
def q11EdgeS000G015082F03LogH1 : Rat := ((167294442647485408353753557097011495376267756666681973706967257282445884138796438611906690906327767 : Rat) / 501324052810688347961515888183444217292599041043912441617791709112086137400966388479047868599988965)
def q11EdgeS000G015082F03LogH2 : Rat := ((25348081869881846902068243457101977467816133249741945835993213075627288224 : Rat) / 126572290051071464583538133192071583957141856813850352908074749063044519495)
def q11EdgeS000G015082F03LogH3 : Rat := ((2743087504879389809831996587451909628442080878065 : Rat) / 19173879073568762909844223711409359636249507688171)
def q11EdgeS000G015082F03LogH4 : Rat := ((14544896510948884046142548 : Rat) / 130705494354865464288523731)
def q11EdgeS000G015082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G015082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G015082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G015082F03LogP1 : Rat := ((2451533872524594157521 : Rat) / 1320257518736014790793169)
def q11EdgeS000G015082F03LogP2 : Rat := ((6010018328135433076707269132729167760865441 : Rat) / 1743079915778978446349474882855396330568137062561)
def q11EdgeS000G015082F03LogP3 : Rat := ((14733763505917645292471020953169345387552690734692232015239131761 : Rat) / 2301314364564935719700693330764937890129851942070006416510449982964445809)
def q11EdgeS000G015082F03LogP4 : Rat := ((36120320304523826130474576875328322850886999659264843316604085673219944951513308124481 : Rat) / 3038327592792050593706156898081480104803630551781287524956313388558097802430099324115441627878721)
def q11EdgeS000G015082F03LogP5 : Rat := ((88550188712978023589437463378723100669722895085371180503251190583376606149059595659111084990013794790371601 : Rat) / 4011374848766801454546871017422924253342231892604344771597064677544036606173468193094419428670687948784213702826527256849)
def q11EdgeS000G015082F03LogP6 : Rat := ((217083787048310622467331232462587855896168097308263933716181665647151469232349738915161136994901888013941634694592240829118961121 : Rat) / 5296047804552913869286919053090449690966725356638167795830711605439467166769590605734786801141812669827841034474585154137024104618206594497664481)
theorem q11EdgeS000G015082F03LogH6_exact : hsum (q11EdgeS000G015082F03LogY ^ 2) 6 0 = q11EdgeS000G015082F03LogH6 := by
  have hBridge1 : q11EdgeS000G015082F03LogY = N3.frac (49512966711) (1149024594487) := rfl
  have hInt2 : (1149024594487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1149024594487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1320257518736014790793169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49512966711 : Int) * (49512966711 : Int) * (1320257518736014790793169 : Int) = (2451533872524594157521 : Int) * 1149024594487 * 1149024594487 := rfl
  have hBridge6 : (q11EdgeS000G015082F03LogY * q11EdgeS000G015082F03LogY) = N3.frac (2451533872524594157521) (1320257518736014790793169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082F03LogY ^ 2) = (q11EdgeS000G015082F03LogY * q11EdgeS000G015082F03LogY) := pow_two q11EdgeS000G015082F03LogY
  have hBridge8 : (q11EdgeS000G015082F03LogY ^ 2) = N3.frac (2451533872524594157521) (1320257518736014790793169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G015082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G015082F03LogH5_exact : hsum (q11EdgeS000G015082F03LogY ^ 2) 5 1 = q11EdgeS000G015082F03LogH5 := by
  have hBridge1 : q11EdgeS000G015082F03LogY = N3.frac (49512966711) (1149024594487) := rfl
  have hInt2 : (1149024594487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1149024594487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1320257518736014790793169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49512966711 : Int) * (49512966711 : Int) * (1320257518736014790793169 : Int) = (2451533872524594157521 : Int) * 1149024594487 * 1149024594487 := rfl
  have hBridge6 : (q11EdgeS000G015082F03LogY * q11EdgeS000G015082F03LogY) = N3.frac (2451533872524594157521) (1320257518736014790793169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082F03LogY ^ 2) = (q11EdgeS000G015082F03LogY * q11EdgeS000G015082F03LogY) := pow_two q11EdgeS000G015082F03LogY
  have hBridge8 : (q11EdgeS000G015082F03LogY ^ 2) = N3.frac (2451533872524594157521) (1320257518736014790793169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1320257518736014790793169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2451533872524594157521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1320257518736014790793169 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G015082F03LogY ^ 2) * q11EdgeS000G015082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G015082F03LogY ^ 2) * q11EdgeS000G015082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G015082F03LogY ^ 2) * q11EdgeS000G015082F03LogH6)) = q11EdgeS000G015082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082F03LogY ^ 2) 5 0 q11EdgeS000G015082F03LogH6 q11EdgeS000G015082F03LogH5 q11EdgeS000G015082F03LogH6_exact hBridge32
theorem q11EdgeS000G015082F03LogH4_exact : hsum (q11EdgeS000G015082F03LogY ^ 2) 4 2 = q11EdgeS000G015082F03LogH4 := by
  have hBridge1 : q11EdgeS000G015082F03LogY = N3.frac (49512966711) (1149024594487) := rfl
  have hInt2 : (1149024594487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1149024594487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1320257518736014790793169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49512966711 : Int) * (49512966711 : Int) * (1320257518736014790793169 : Int) = (2451533872524594157521 : Int) * 1149024594487 * 1149024594487 := rfl
  have hBridge6 : (q11EdgeS000G015082F03LogY * q11EdgeS000G015082F03LogY) = N3.frac (2451533872524594157521) (1320257518736014790793169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082F03LogY ^ 2) = (q11EdgeS000G015082F03LogY * q11EdgeS000G015082F03LogY) := pow_two q11EdgeS000G015082F03LogY
  have hBridge8 : (q11EdgeS000G015082F03LogY ^ 2) = N3.frac (2451533872524594157521) (1320257518736014790793169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082F03LogH4 = N3.frac (14544896510948884046142548) (130705494354865464288523731) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1320257518736014790793169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14522832706096162698724859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2451533872524594157521 : Int) * (1 : Int) * (14522832706096162698724859 : Int) = (2451533872524594157521 : Int) * 1320257518736014790793169 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G015082F03LogY ^ 2) * q11EdgeS000G015082F03LogH5) = N3.frac (2451533872524594157521) (14522832706096162698724859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14522832706096162698724859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (130705494354865464288523731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14522832706096162698724859 + (2451533872524594157521 : Int) * 9) * (130705494354865464288523731 : Int) = (14544896510948884046142548 : Int) * 9 * 14522832706096162698724859 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G015082F03LogY ^ 2) * q11EdgeS000G015082F03LogH5)) = N3.frac (14544896510948884046142548) (130705494354865464288523731) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (130705494354865464288523731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (130705494354865464288523731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14544896510948884046142548 : Int) * 130705494354865464288523731 = (14544896510948884046142548 : Int) * 130705494354865464288523731 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G015082F03LogY ^ 2) * q11EdgeS000G015082F03LogH5)) = q11EdgeS000G015082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082F03LogY ^ 2) 4 1 q11EdgeS000G015082F03LogH5 q11EdgeS000G015082F03LogH4 q11EdgeS000G015082F03LogH5_exact hBridge32
theorem q11EdgeS000G015082F03LogH3_exact : hsum (q11EdgeS000G015082F03LogY ^ 2) 3 3 = q11EdgeS000G015082F03LogH3 := by
  have hBridge1 : q11EdgeS000G015082F03LogY = N3.frac (49512966711) (1149024594487) := rfl
  have hInt2 : (1149024594487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1149024594487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1320257518736014790793169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49512966711 : Int) * (49512966711 : Int) * (1320257518736014790793169 : Int) = (2451533872524594157521 : Int) * 1149024594487 * 1149024594487 := rfl
  have hBridge6 : (q11EdgeS000G015082F03LogY * q11EdgeS000G015082F03LogY) = N3.frac (2451533872524594157521) (1320257518736014790793169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082F03LogY ^ 2) = (q11EdgeS000G015082F03LogY * q11EdgeS000G015082F03LogY) := pow_two q11EdgeS000G015082F03LogY
  have hBridge8 : (q11EdgeS000G015082F03LogY ^ 2) = N3.frac (2451533872524594157521) (1320257518736014790793169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082F03LogH3 = N3.frac (2743087504879389809831996587451909628442080878065) (19173879073568762909844223711409359636249507688171) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082F03LogH4 = N3.frac (14544896510948884046142548) (130705494354865464288523731) := rfl
  have hInt19 : (1320257518736014790793169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (130705494354865464288523731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19173879073568762909844223711409359636249507688171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2451533872524594157521 : Int) * (14544896510948884046142548 : Int) * (19173879073568762909844223711409359636249507688171 : Int) = (3961922940995108425678914393429680406436922612 : Int) * 1320257518736014790793169 * 130705494354865464288523731 := rfl
  have hBridge23 : ((q11EdgeS000G015082F03LogY ^ 2) * q11EdgeS000G015082F03LogH4) = N3.frac (3961922940995108425678914393429680406436922612) (19173879073568762909844223711409359636249507688171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19173879073568762909844223711409359636249507688171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19173879073568762909844223711409359636249507688171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19173879073568762909844223711409359636249507688171 + (3961922940995108425678914393429680406436922612 : Int) * 7) * (19173879073568762909844223711409359636249507688171 : Int) = (2743087504879389809831996587451909628442080878065 : Int) * 7 * 19173879073568762909844223711409359636249507688171 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G015082F03LogY ^ 2) * q11EdgeS000G015082F03LogH4)) = N3.frac (2743087504879389809831996587451909628442080878065) (19173879073568762909844223711409359636249507688171) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19173879073568762909844223711409359636249507688171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19173879073568762909844223711409359636249507688171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2743087504879389809831996587451909628442080878065 : Int) * 19173879073568762909844223711409359636249507688171 = (2743087504879389809831996587451909628442080878065 : Int) * 19173879073568762909844223711409359636249507688171 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G015082F03LogY ^ 2) * q11EdgeS000G015082F03LogH4)) = q11EdgeS000G015082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082F03LogY ^ 2) 3 2 q11EdgeS000G015082F03LogH4 q11EdgeS000G015082F03LogH3 q11EdgeS000G015082F03LogH4_exact hBridge32
theorem q11EdgeS000G015082F03LogH2_exact : hsum (q11EdgeS000G015082F03LogY ^ 2) 2 4 = q11EdgeS000G015082F03LogH2 := by
  have hBridge1 : q11EdgeS000G015082F03LogY = N3.frac (49512966711) (1149024594487) := rfl
  have hInt2 : (1149024594487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1149024594487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1320257518736014790793169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49512966711 : Int) * (49512966711 : Int) * (1320257518736014790793169 : Int) = (2451533872524594157521 : Int) * 1149024594487 * 1149024594487 := rfl
  have hBridge6 : (q11EdgeS000G015082F03LogY * q11EdgeS000G015082F03LogY) = N3.frac (2451533872524594157521) (1320257518736014790793169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082F03LogY ^ 2) = (q11EdgeS000G015082F03LogY * q11EdgeS000G015082F03LogY) := pow_two q11EdgeS000G015082F03LogY
  have hBridge8 : (q11EdgeS000G015082F03LogY ^ 2) = N3.frac (2451533872524594157521) (1320257518736014790793169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082F03LogH2 = N3.frac (25348081869881846902068243457101977467816133249741945835993213075627288224) (126572290051071464583538133192071583957141856813850352908074749063044519495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082F03LogH3 = N3.frac (2743087504879389809831996587451909628442080878065) (19173879073568762909844223711409359636249507688171) := rfl
  have hInt19 : (1320257518736014790793169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19173879073568762909844223711409359636249507688171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25314458010214292916707626638414316791428371362770070581614949812608903899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2451533872524594157521 : Int) * (2743087504879389809831996587451909628442080878065 : Int) * (25314458010214292916707626638414316791428371362770070581614949812608903899 : Int) = (6724771933510797072123363737532135277552377394375050875652652603676865 : Int) * 1320257518736014790793169 * 19173879073568762909844223711409359636249507688171 := rfl
  have hBridge23 : ((q11EdgeS000G015082F03LogY ^ 2) * q11EdgeS000G015082F03LogH3) = N3.frac (6724771933510797072123363737532135277552377394375050875652652603676865) (25314458010214292916707626638414316791428371362770070581614949812608903899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25314458010214292916707626638414316791428371362770070581614949812608903899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (126572290051071464583538133192071583957141856813850352908074749063044519495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 25314458010214292916707626638414316791428371362770070581614949812608903899 + (6724771933510797072123363737532135277552377394375050875652652603676865 : Int) * 5) * (126572290051071464583538133192071583957141856813850352908074749063044519495 : Int) = (25348081869881846902068243457101977467816133249741945835993213075627288224 : Int) * 5 * 25314458010214292916707626638414316791428371362770070581614949812608903899 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G015082F03LogY ^ 2) * q11EdgeS000G015082F03LogH3)) = N3.frac (25348081869881846902068243457101977467816133249741945835993213075627288224) (126572290051071464583538133192071583957141856813850352908074749063044519495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (126572290051071464583538133192071583957141856813850352908074749063044519495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (126572290051071464583538133192071583957141856813850352908074749063044519495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25348081869881846902068243457101977467816133249741945835993213075627288224 : Int) * 126572290051071464583538133192071583957141856813850352908074749063044519495 = (25348081869881846902068243457101977467816133249741945835993213075627288224 : Int) * 126572290051071464583538133192071583957141856813850352908074749063044519495 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G015082F03LogY ^ 2) * q11EdgeS000G015082F03LogH3)) = q11EdgeS000G015082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082F03LogY ^ 2) 2 3 q11EdgeS000G015082F03LogH3 q11EdgeS000G015082F03LogH2 q11EdgeS000G015082F03LogH3_exact hBridge32
theorem q11EdgeS000G015082F03LogH1_exact : hsum (q11EdgeS000G015082F03LogY ^ 2) 1 5 = q11EdgeS000G015082F03LogH1 := by
  have hBridge1 : q11EdgeS000G015082F03LogY = N3.frac (49512966711) (1149024594487) := rfl
  have hInt2 : (1149024594487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1149024594487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1320257518736014790793169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49512966711 : Int) * (49512966711 : Int) * (1320257518736014790793169 : Int) = (2451533872524594157521 : Int) * 1149024594487 * 1149024594487 := rfl
  have hBridge6 : (q11EdgeS000G015082F03LogY * q11EdgeS000G015082F03LogY) = N3.frac (2451533872524594157521) (1320257518736014790793169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082F03LogY ^ 2) = (q11EdgeS000G015082F03LogY * q11EdgeS000G015082F03LogY) := pow_two q11EdgeS000G015082F03LogY
  have hBridge8 : (q11EdgeS000G015082F03LogY ^ 2) = N3.frac (2451533872524594157521) (1320257518736014790793169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082F03LogH1 = N3.frac (167294442647485408353753557097011495376267756666681973706967257282445884138796438611906690906327767) (501324052810688347961515888183444217292599041043912441617791709112086137400966388479047868599988965) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082F03LogH2 = N3.frac (25348081869881846902068243457101977467816133249741945835993213075627288224) (126572290051071464583538133192071583957141856813850352908074749063044519495) := rfl
  have hInt19 : (1320257518736014790793169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (126572290051071464583538133192071583957141856813850352908074749063044519495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (167108017603562782653838629394481405764199680347970813872597236370695379133655462826349289533329655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2451533872524594157521 : Int) * (25348081869881846902068243457101977467816133249741945835993213075627288224 : Int) * (167108017603562782653838629394481405764199680347970813872597236370695379133655462826349289533329655 : Int) = (62141681307541899971642567510029870689358772903719944790006970583501668380325261852467124332704 : Int) * 1320257518736014790793169 * 126572290051071464583538133192071583957141856813850352908074749063044519495 := rfl
  have hBridge23 : ((q11EdgeS000G015082F03LogY ^ 2) * q11EdgeS000G015082F03LogH2) = N3.frac (62141681307541899971642567510029870689358772903719944790006970583501668380325261852467124332704) (167108017603562782653838629394481405764199680347970813872597236370695379133655462826349289533329655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (167108017603562782653838629394481405764199680347970813872597236370695379133655462826349289533329655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (501324052810688347961515888183444217292599041043912441617791709112086137400966388479047868599988965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 167108017603562782653838629394481405764199680347970813872597236370695379133655462826349289533329655 + (62141681307541899971642567510029870689358772903719944790006970583501668380325261852467124332704 : Int) * 3) * (501324052810688347961515888183444217292599041043912441617791709112086137400966388479047868599988965 : Int) = (167294442647485408353753557097011495376267756666681973706967257282445884138796438611906690906327767 : Int) * 3 * 167108017603562782653838629394481405764199680347970813872597236370695379133655462826349289533329655 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G015082F03LogY ^ 2) * q11EdgeS000G015082F03LogH2)) = N3.frac (167294442647485408353753557097011495376267756666681973706967257282445884138796438611906690906327767) (501324052810688347961515888183444217292599041043912441617791709112086137400966388479047868599988965) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (501324052810688347961515888183444217292599041043912441617791709112086137400966388479047868599988965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (501324052810688347961515888183444217292599041043912441617791709112086137400966388479047868599988965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (167294442647485408353753557097011495376267756666681973706967257282445884138796438611906690906327767 : Int) * 501324052810688347961515888183444217292599041043912441617791709112086137400966388479047868599988965 = (167294442647485408353753557097011495376267756666681973706967257282445884138796438611906690906327767 : Int) * 501324052810688347961515888183444217292599041043912441617791709112086137400966388479047868599988965 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G015082F03LogY ^ 2) * q11EdgeS000G015082F03LogH2)) = q11EdgeS000G015082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082F03LogY ^ 2) 1 4 q11EdgeS000G015082F03LogH2 q11EdgeS000G015082F03LogH1 q11EdgeS000G015082F03LogH2_exact hBridge32
theorem q11EdgeS000G015082F03LogH0_exact : hsum (q11EdgeS000G015082F03LogY ^ 2) 0 6 = q11EdgeS000G015082F03LogH0 := by
  have hBridge1 : q11EdgeS000G015082F03LogY = N3.frac (49512966711) (1149024594487) := rfl
  have hInt2 : (1149024594487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1149024594487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1320257518736014790793169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49512966711 : Int) * (49512966711 : Int) * (1320257518736014790793169 : Int) = (2451533872524594157521 : Int) * 1149024594487 * 1149024594487 := rfl
  have hBridge6 : (q11EdgeS000G015082F03LogY * q11EdgeS000G015082F03LogY) = N3.frac (2451533872524594157521) (1320257518736014790793169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082F03LogY ^ 2) = (q11EdgeS000G015082F03LogY * q11EdgeS000G015082F03LogY) := pow_two q11EdgeS000G015082F03LogY
  have hBridge8 : (q11EdgeS000G015082F03LogY ^ 2) = N3.frac (2451533872524594157521) (1320257518736014790793169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082F03LogH0 = N3.frac (220762326013119224507212433112976929825059972595336825852205330029865379578752505209893776513422778944841784252411417188564) (220625616682174080000077905958260833933822754093238962437838557264922013339540750620193068576887837183131753655458999126695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082F03LogH1 = N3.frac (167294442647485408353753557097011495376267756666681973706967257282445884138796438611906690906327767) (501324052810688347961515888183444217292599041043912441617791709112086137400966388479047868599988965) := rfl
  have hInt19 : (1320257518736014790793169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (501324052810688347961515888183444217292599041043912441617791709112086137400966388479047868599988965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (220625616682174080000077905958260833933822754093238962437838557264922013339540750620193068576887837183131753655458999126695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2451533872524594157521 : Int) * (167294442647485408353753557097011495376267756666681973706967257282445884138796438611906690906327767 : Int) * (220625616682174080000077905958260833933822754093238962437838557264922013339540750620193068576887837183131753655458999126695 : Int) = (136709330945144507134527154716095891237218502097863414366772764943366239211754589700707936534941761710030596952418061869 : Int) * 1320257518736014790793169 * 501324052810688347961515888183444217292599041043912441617791709112086137400966388479047868599988965 := rfl
  have hBridge23 : ((q11EdgeS000G015082F03LogY ^ 2) * q11EdgeS000G015082F03LogH1) = N3.frac (136709330945144507134527154716095891237218502097863414366772764943366239211754589700707936534941761710030596952418061869) (220625616682174080000077905958260833933822754093238962437838557264922013339540750620193068576887837183131753655458999126695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (220625616682174080000077905958260833933822754093238962437838557264922013339540750620193068576887837183131753655458999126695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (220625616682174080000077905958260833933822754093238962437838557264922013339540750620193068576887837183131753655458999126695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 220625616682174080000077905958260833933822754093238962437838557264922013339540750620193068576887837183131753655458999126695 + (136709330945144507134527154716095891237218502097863414366772764943366239211754589700707936534941761710030596952418061869 : Int) * 1) * (220625616682174080000077905958260833933822754093238962437838557264922013339540750620193068576887837183131753655458999126695 : Int) = (220762326013119224507212433112976929825059972595336825852205330029865379578752505209893776513422778944841784252411417188564 : Int) * 1 * 220625616682174080000077905958260833933822754093238962437838557264922013339540750620193068576887837183131753655458999126695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G015082F03LogY ^ 2) * q11EdgeS000G015082F03LogH1)) = N3.frac (220762326013119224507212433112976929825059972595336825852205330029865379578752505209893776513422778944841784252411417188564) (220625616682174080000077905958260833933822754093238962437838557264922013339540750620193068576887837183131753655458999126695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (220625616682174080000077905958260833933822754093238962437838557264922013339540750620193068576887837183131753655458999126695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (220625616682174080000077905958260833933822754093238962437838557264922013339540750620193068576887837183131753655458999126695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (220762326013119224507212433112976929825059972595336825852205330029865379578752505209893776513422778944841784252411417188564 : Int) * 220625616682174080000077905958260833933822754093238962437838557264922013339540750620193068576887837183131753655458999126695 = (220762326013119224507212433112976929825059972595336825852205330029865379578752505209893776513422778944841784252411417188564 : Int) * 220625616682174080000077905958260833933822754093238962437838557264922013339540750620193068576887837183131753655458999126695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G015082F03LogY ^ 2) * q11EdgeS000G015082F03LogH1)) = q11EdgeS000G015082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082F03LogY ^ 2) 0 5 q11EdgeS000G015082F03LogH1 q11EdgeS000G015082F03LogH0 q11EdgeS000G015082F03LogH1_exact hBridge32
theorem q11EdgeS000G015082F03LogP0_exact : (q11EdgeS000G015082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G015082F03LogP0 := by
  have hBridge1 : q11EdgeS000G015082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G015082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G015082F03LogP1_exact : (q11EdgeS000G015082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G015082F03LogP1 := by
  have hBridge1 : q11EdgeS000G015082F03LogP1 = N3.frac (2451533872524594157521) (1320257518736014790793169) := rfl
  have hBridge2 : q11EdgeS000G015082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G015082F03LogY = N3.frac (49512966711) (1149024594487) := rfl
  have hInt4 : (1149024594487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1149024594487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1320257518736014790793169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49512966711 : Int) * (49512966711 : Int) * (1320257518736014790793169 : Int) = (2451533872524594157521 : Int) * 1149024594487 * 1149024594487 := rfl
  have hBridge8 : (q11EdgeS000G015082F03LogY * q11EdgeS000G015082F03LogY) = N3.frac (2451533872524594157521) (1320257518736014790793169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082F03LogY ^ 2) = (q11EdgeS000G015082F03LogY * q11EdgeS000G015082F03LogY) := pow_two q11EdgeS000G015082F03LogY
  have hBridge10 : (q11EdgeS000G015082F03LogY ^ 2) = N3.frac (2451533872524594157521) (1320257518736014790793169) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1320257518736014790793169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1320257518736014790793169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2451533872524594157521 : Int) * (1320257518736014790793169 : Int) = (2451533872524594157521 : Int) * 1 * 1320257518736014790793169 := rfl
  have hBridge15 : (q11EdgeS000G015082F03LogP0 * (q11EdgeS000G015082F03LogY ^ 2)) = N3.frac (2451533872524594157521) (1320257518736014790793169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1320257518736014790793169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1320257518736014790793169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2451533872524594157521 : Int) * 1320257518736014790793169 = (2451533872524594157521 : Int) * 1320257518736014790793169 := rfl
  have hBridge19 : (q11EdgeS000G015082F03LogP0 * (q11EdgeS000G015082F03LogY ^ 2)) = q11EdgeS000G015082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082F03LogY ^ 2) 0 q11EdgeS000G015082F03LogP0 q11EdgeS000G015082F03LogP1 q11EdgeS000G015082F03LogP0_exact hBridge19
theorem q11EdgeS000G015082F03LogP2_exact : (q11EdgeS000G015082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G015082F03LogP2 := by
  have hBridge1 : q11EdgeS000G015082F03LogP2 = N3.frac (6010018328135433076707269132729167760865441) (1743079915778978446349474882855396330568137062561) := rfl
  have hBridge2 : q11EdgeS000G015082F03LogP1 = N3.frac (2451533872524594157521) (1320257518736014790793169) := rfl
  have hBridge3 : q11EdgeS000G015082F03LogY = N3.frac (49512966711) (1149024594487) := rfl
  have hInt4 : (1149024594487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1149024594487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1320257518736014790793169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49512966711 : Int) * (49512966711 : Int) * (1320257518736014790793169 : Int) = (2451533872524594157521 : Int) * 1149024594487 * 1149024594487 := rfl
  have hBridge8 : (q11EdgeS000G015082F03LogY * q11EdgeS000G015082F03LogY) = N3.frac (2451533872524594157521) (1320257518736014790793169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082F03LogY ^ 2) = (q11EdgeS000G015082F03LogY * q11EdgeS000G015082F03LogY) := pow_two q11EdgeS000G015082F03LogY
  have hBridge10 : (q11EdgeS000G015082F03LogY ^ 2) = N3.frac (2451533872524594157521) (1320257518736014790793169) := hBridge9.trans hBridge8
  have hInt11 : (1320257518736014790793169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1320257518736014790793169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1743079915778978446349474882855396330568137062561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2451533872524594157521 : Int) * (2451533872524594157521 : Int) * (1743079915778978446349474882855396330568137062561 : Int) = (6010018328135433076707269132729167760865441 : Int) * 1320257518736014790793169 * 1320257518736014790793169 := rfl
  have hBridge15 : (q11EdgeS000G015082F03LogP1 * (q11EdgeS000G015082F03LogY ^ 2)) = N3.frac (6010018328135433076707269132729167760865441) (1743079915778978446349474882855396330568137062561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1743079915778978446349474882855396330568137062561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1743079915778978446349474882855396330568137062561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6010018328135433076707269132729167760865441 : Int) * 1743079915778978446349474882855396330568137062561 = (6010018328135433076707269132729167760865441 : Int) * 1743079915778978446349474882855396330568137062561 := rfl
  have hBridge19 : (q11EdgeS000G015082F03LogP1 * (q11EdgeS000G015082F03LogY ^ 2)) = q11EdgeS000G015082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082F03LogY ^ 2) 1 q11EdgeS000G015082F03LogP1 q11EdgeS000G015082F03LogP2 q11EdgeS000G015082F03LogP1_exact hBridge19
theorem q11EdgeS000G015082F03LogP3_exact : (q11EdgeS000G015082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G015082F03LogP3 := by
  have hBridge1 : q11EdgeS000G015082F03LogP3 = N3.frac (14733763505917645292471020953169345387552690734692232015239131761) (2301314364564935719700693330764937890129851942070006416510449982964445809) := rfl
  have hBridge2 : q11EdgeS000G015082F03LogP2 = N3.frac (6010018328135433076707269132729167760865441) (1743079915778978446349474882855396330568137062561) := rfl
  have hBridge3 : q11EdgeS000G015082F03LogY = N3.frac (49512966711) (1149024594487) := rfl
  have hInt4 : (1149024594487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1149024594487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1320257518736014790793169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49512966711 : Int) * (49512966711 : Int) * (1320257518736014790793169 : Int) = (2451533872524594157521 : Int) * 1149024594487 * 1149024594487 := rfl
  have hBridge8 : (q11EdgeS000G015082F03LogY * q11EdgeS000G015082F03LogY) = N3.frac (2451533872524594157521) (1320257518736014790793169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082F03LogY ^ 2) = (q11EdgeS000G015082F03LogY * q11EdgeS000G015082F03LogY) := pow_two q11EdgeS000G015082F03LogY
  have hBridge10 : (q11EdgeS000G015082F03LogY ^ 2) = N3.frac (2451533872524594157521) (1320257518736014790793169) := hBridge9.trans hBridge8
  have hInt11 : (1743079915778978446349474882855396330568137062561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1320257518736014790793169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2301314364564935719700693330764937890129851942070006416510449982964445809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6010018328135433076707269132729167760865441 : Int) * (2451533872524594157521 : Int) * (2301314364564935719700693330764937890129851942070006416510449982964445809 : Int) = (14733763505917645292471020953169345387552690734692232015239131761 : Int) * 1743079915778978446349474882855396330568137062561 * 1320257518736014790793169 := rfl
  have hBridge15 : (q11EdgeS000G015082F03LogP2 * (q11EdgeS000G015082F03LogY ^ 2)) = N3.frac (14733763505917645292471020953169345387552690734692232015239131761) (2301314364564935719700693330764937890129851942070006416510449982964445809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2301314364564935719700693330764937890129851942070006416510449982964445809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2301314364564935719700693330764937890129851942070006416510449982964445809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14733763505917645292471020953169345387552690734692232015239131761 : Int) * 2301314364564935719700693330764937890129851942070006416510449982964445809 = (14733763505917645292471020953169345387552690734692232015239131761 : Int) * 2301314364564935719700693330764937890129851942070006416510449982964445809 := rfl
  have hBridge19 : (q11EdgeS000G015082F03LogP2 * (q11EdgeS000G015082F03LogY ^ 2)) = q11EdgeS000G015082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082F03LogY ^ 2) 2 q11EdgeS000G015082F03LogP2 q11EdgeS000G015082F03LogP3 q11EdgeS000G015082F03LogP2_exact hBridge19
theorem q11EdgeS000G015082F03LogP4_exact : (q11EdgeS000G015082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G015082F03LogP4 := by
  have hBridge1 : q11EdgeS000G015082F03LogP4 = N3.frac (36120320304523826130474576875328322850886999659264843316604085673219944951513308124481) (3038327592792050593706156898081480104803630551781287524956313388558097802430099324115441627878721) := rfl
  have hBridge2 : q11EdgeS000G015082F03LogP3 = N3.frac (14733763505917645292471020953169345387552690734692232015239131761) (2301314364564935719700693330764937890129851942070006416510449982964445809) := rfl
  have hBridge3 : q11EdgeS000G015082F03LogY = N3.frac (49512966711) (1149024594487) := rfl
  have hInt4 : (1149024594487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1149024594487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1320257518736014790793169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49512966711 : Int) * (49512966711 : Int) * (1320257518736014790793169 : Int) = (2451533872524594157521 : Int) * 1149024594487 * 1149024594487 := rfl
  have hBridge8 : (q11EdgeS000G015082F03LogY * q11EdgeS000G015082F03LogY) = N3.frac (2451533872524594157521) (1320257518736014790793169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082F03LogY ^ 2) = (q11EdgeS000G015082F03LogY * q11EdgeS000G015082F03LogY) := pow_two q11EdgeS000G015082F03LogY
  have hBridge10 : (q11EdgeS000G015082F03LogY ^ 2) = N3.frac (2451533872524594157521) (1320257518736014790793169) := hBridge9.trans hBridge8
  have hInt11 : (2301314364564935719700693330764937890129851942070006416510449982964445809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1320257518736014790793169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3038327592792050593706156898081480104803630551781287524956313388558097802430099324115441627878721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14733763505917645292471020953169345387552690734692232015239131761 : Int) * (2451533872524594157521 : Int) * (3038327592792050593706156898081480104803630551781287524956313388558097802430099324115441627878721 : Int) = (36120320304523826130474576875328322850886999659264843316604085673219944951513308124481 : Int) * 2301314364564935719700693330764937890129851942070006416510449982964445809 * 1320257518736014790793169 := rfl
  have hBridge15 : (q11EdgeS000G015082F03LogP3 * (q11EdgeS000G015082F03LogY ^ 2)) = N3.frac (36120320304523826130474576875328322850886999659264843316604085673219944951513308124481) (3038327592792050593706156898081480104803630551781287524956313388558097802430099324115441627878721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3038327592792050593706156898081480104803630551781287524956313388558097802430099324115441627878721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3038327592792050593706156898081480104803630551781287524956313388558097802430099324115441627878721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36120320304523826130474576875328322850886999659264843316604085673219944951513308124481 : Int) * 3038327592792050593706156898081480104803630551781287524956313388558097802430099324115441627878721 = (36120320304523826130474576875328322850886999659264843316604085673219944951513308124481 : Int) * 3038327592792050593706156898081480104803630551781287524956313388558097802430099324115441627878721 := rfl
  have hBridge19 : (q11EdgeS000G015082F03LogP3 * (q11EdgeS000G015082F03LogY ^ 2)) = q11EdgeS000G015082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082F03LogY ^ 2) 3 q11EdgeS000G015082F03LogP3 q11EdgeS000G015082F03LogP4 q11EdgeS000G015082F03LogP3_exact hBridge19
theorem q11EdgeS000G015082F03LogP5_exact : (q11EdgeS000G015082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G015082F03LogP5 := by
  have hBridge1 : q11EdgeS000G015082F03LogP5 = N3.frac (88550188712978023589437463378723100669722895085371180503251190583376606149059595659111084990013794790371601) (4011374848766801454546871017422924253342231892604344771597064677544036606173468193094419428670687948784213702826527256849) := rfl
  have hBridge2 : q11EdgeS000G015082F03LogP4 = N3.frac (36120320304523826130474576875328322850886999659264843316604085673219944951513308124481) (3038327592792050593706156898081480104803630551781287524956313388558097802430099324115441627878721) := rfl
  have hBridge3 : q11EdgeS000G015082F03LogY = N3.frac (49512966711) (1149024594487) := rfl
  have hInt4 : (1149024594487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1149024594487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1320257518736014790793169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49512966711 : Int) * (49512966711 : Int) * (1320257518736014790793169 : Int) = (2451533872524594157521 : Int) * 1149024594487 * 1149024594487 := rfl
  have hBridge8 : (q11EdgeS000G015082F03LogY * q11EdgeS000G015082F03LogY) = N3.frac (2451533872524594157521) (1320257518736014790793169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082F03LogY ^ 2) = (q11EdgeS000G015082F03LogY * q11EdgeS000G015082F03LogY) := pow_two q11EdgeS000G015082F03LogY
  have hBridge10 : (q11EdgeS000G015082F03LogY ^ 2) = N3.frac (2451533872524594157521) (1320257518736014790793169) := hBridge9.trans hBridge8
  have hInt11 : (3038327592792050593706156898081480104803630551781287524956313388558097802430099324115441627878721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1320257518736014790793169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4011374848766801454546871017422924253342231892604344771597064677544036606173468193094419428670687948784213702826527256849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36120320304523826130474576875328322850886999659264843316604085673219944951513308124481 : Int) * (2451533872524594157521 : Int) * (4011374848766801454546871017422924253342231892604344771597064677544036606173468193094419428670687948784213702826527256849 : Int) = (88550188712978023589437463378723100669722895085371180503251190583376606149059595659111084990013794790371601 : Int) * 3038327592792050593706156898081480104803630551781287524956313388558097802430099324115441627878721 * 1320257518736014790793169 := rfl
  have hBridge15 : (q11EdgeS000G015082F03LogP4 * (q11EdgeS000G015082F03LogY ^ 2)) = N3.frac (88550188712978023589437463378723100669722895085371180503251190583376606149059595659111084990013794790371601) (4011374848766801454546871017422924253342231892604344771597064677544036606173468193094419428670687948784213702826527256849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4011374848766801454546871017422924253342231892604344771597064677544036606173468193094419428670687948784213702826527256849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4011374848766801454546871017422924253342231892604344771597064677544036606173468193094419428670687948784213702826527256849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (88550188712978023589437463378723100669722895085371180503251190583376606149059595659111084990013794790371601 : Int) * 4011374848766801454546871017422924253342231892604344771597064677544036606173468193094419428670687948784213702826527256849 = (88550188712978023589437463378723100669722895085371180503251190583376606149059595659111084990013794790371601 : Int) * 4011374848766801454546871017422924253342231892604344771597064677544036606173468193094419428670687948784213702826527256849 := rfl
  have hBridge19 : (q11EdgeS000G015082F03LogP4 * (q11EdgeS000G015082F03LogY ^ 2)) = q11EdgeS000G015082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082F03LogY ^ 2) 4 q11EdgeS000G015082F03LogP4 q11EdgeS000G015082F03LogP5 q11EdgeS000G015082F03LogP4_exact hBridge19
theorem q11EdgeS000G015082F03LogP6_exact : (q11EdgeS000G015082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G015082F03LogP6 := by
  have hBridge1 : q11EdgeS000G015082F03LogP6 = N3.frac (217083787048310622467331232462587855896168097308263933716181665647151469232349738915161136994901888013941634694592240829118961121) (5296047804552913869286919053090449690966725356638167795830711605439467166769590605734786801141812669827841034474585154137024104618206594497664481) := rfl
  have hBridge2 : q11EdgeS000G015082F03LogP5 = N3.frac (88550188712978023589437463378723100669722895085371180503251190583376606149059595659111084990013794790371601) (4011374848766801454546871017422924253342231892604344771597064677544036606173468193094419428670687948784213702826527256849) := rfl
  have hBridge3 : q11EdgeS000G015082F03LogY = N3.frac (49512966711) (1149024594487) := rfl
  have hInt4 : (1149024594487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1149024594487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1320257518736014790793169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49512966711 : Int) * (49512966711 : Int) * (1320257518736014790793169 : Int) = (2451533872524594157521 : Int) * 1149024594487 * 1149024594487 := rfl
  have hBridge8 : (q11EdgeS000G015082F03LogY * q11EdgeS000G015082F03LogY) = N3.frac (2451533872524594157521) (1320257518736014790793169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082F03LogY ^ 2) = (q11EdgeS000G015082F03LogY * q11EdgeS000G015082F03LogY) := pow_two q11EdgeS000G015082F03LogY
  have hBridge10 : (q11EdgeS000G015082F03LogY ^ 2) = N3.frac (2451533872524594157521) (1320257518736014790793169) := hBridge9.trans hBridge8
  have hInt11 : (4011374848766801454546871017422924253342231892604344771597064677544036606173468193094419428670687948784213702826527256849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1320257518736014790793169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5296047804552913869286919053090449690966725356638167795830711605439467166769590605734786801141812669827841034474585154137024104618206594497664481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (88550188712978023589437463378723100669722895085371180503251190583376606149059595659111084990013794790371601 : Int) * (2451533872524594157521 : Int) * (5296047804552913869286919053090449690966725356638167795830711605439467166769590605734786801141812669827841034474585154137024104618206594497664481 : Int) = (217083787048310622467331232462587855896168097308263933716181665647151469232349738915161136994901888013941634694592240829118961121 : Int) * 4011374848766801454546871017422924253342231892604344771597064677544036606173468193094419428670687948784213702826527256849 * 1320257518736014790793169 := rfl
  have hBridge15 : (q11EdgeS000G015082F03LogP5 * (q11EdgeS000G015082F03LogY ^ 2)) = N3.frac (217083787048310622467331232462587855896168097308263933716181665647151469232349738915161136994901888013941634694592240829118961121) (5296047804552913869286919053090449690966725356638167795830711605439467166769590605734786801141812669827841034474585154137024104618206594497664481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5296047804552913869286919053090449690966725356638167795830711605439467166769590605734786801141812669827841034474585154137024104618206594497664481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5296047804552913869286919053090449690966725356638167795830711605439467166769590605734786801141812669827841034474585154137024104618206594497664481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (217083787048310622467331232462587855896168097308263933716181665647151469232349738915161136994901888013941634694592240829118961121 : Int) * 5296047804552913869286919053090449690966725356638167795830711605439467166769590605734786801141812669827841034474585154137024104618206594497664481 = (217083787048310622467331232462587855896168097308263933716181665647151469232349738915161136994901888013941634694592240829118961121 : Int) * 5296047804552913869286919053090449690966725356638167795830711605439467166769590605734786801141812669827841034474585154137024104618206594497664481 := rfl
  have hBridge19 : (q11EdgeS000G015082F03LogP5 * (q11EdgeS000G015082F03LogY ^ 2)) = q11EdgeS000G015082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082F03LogY ^ 2) 5 q11EdgeS000G015082F03LogP5 q11EdgeS000G015082F03LogP6 q11EdgeS000G015082F03LogP5_exact hBridge19
def q11EdgeS000G015082F03LogPositive : QI := ⟨((1952717208787 : Rat) / 549755813888), ((3905434417575 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G015082F03LogPositive_exact : logPos q11EdgeS000G015082F03LogArgument q11EdgeS000G015082F03LogK = q11EdgeS000G015082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G015082F03LogArgument q11EdgeS000G015082F03LogK q11EdgeS000G015082F03LogDown q11EdgeS000G015082F03LogUp q11EdgeS000G015082F03LogY q11EdgeS000G015082F03LogH0 q11EdgeS000G015082F03LogP6 q11EdgeS000G015082F03LogPositive
    q11EdgeS000G015082F03LogDown_exact q11EdgeS000G015082F03LogUp_exact q11EdgeS000G015082F03LogY_exact q11EdgeS000G015082F03LogH0_exact q11EdgeS000G015082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082F03LogDown = N3.frac (599268780599) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G015082F03LogUp = N3.frac (1198537561199) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G015082F03LogY = N3.frac (49512966711) (1149024594487) := rfl
  have hBridge7 : q11EdgeS000G015082F03LogH0 = N3.frac (220762326013119224507212433112976929825059972595336825852205330029865379578752505209893776513422778944841784252411417188564) (220625616682174080000077905958260833933822754093238962437838557264922013339540750620193068576887837183131753655458999126695) := rfl
  have hBridge8 : q11EdgeS000G015082F03LogP6 = N3.frac (217083787048310622467331232462587855896168097308263933716181665647151469232349738915161136994901888013941634694592240829118961121) (5296047804552913869286919053090449690966725356638167795830711605439467166769590605734786801141812669827841034474585154137024104618206594497664481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (599268780599 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 599268780598 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G015082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1149024594487 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1149024594486 rfl
  have hInt15 : (0 : Int) * 1149024594487 ≤ (49512966711 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49512966711 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G015082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1149024594487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (220625616682174080000077905958260833933822754093238962437838557264922013339540750620193068576887837183131753655458999126695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (253504259741679374633631812822098775858585139015717418203526073206100144207145415624178934375206729299830443600656956385405609511530465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (49512966711 : Int) * (220762326013119224507212433112976929825059972595336825852205330029865379578752505209893776513422778944841784252411417188564 : Int) * (253504259741679374633631812822098775858585139015717418203526073206100144207145415624178934375206729299830443600656956385405609511530465 : Int) = (10930597698930501512299744580128140828539177476691484532252646711705493174894151993365324624355175698565062968851490520733702541893004 : Int) * 1149024594487 * 220625616682174080000077905958260833933822754093238962437838557264922013339540750620193068576887837183131753655458999126695 := rfl
  have hBridge21 : (q11EdgeS000G015082F03LogY * q11EdgeS000G015082F03LogH0) = N3.frac (10930597698930501512299744580128140828539177476691484532252646711705493174894151993365324624355175698565062968851490520733702541893004) (253504259741679374633631812822098775858585139015717418203526073206100144207145415624178934375206729299830443600656956385405609511530465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (253504259741679374633631812822098775858585139015717418203526073206100144207145415624178934375206729299830443600656956385405609511530465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (253504259741679374633631812822098775858585139015717418203526073206100144207145415624178934375206729299830443600656956385405609511530465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (10930597698930501512299744580128140828539177476691484532252646711705493174894151993365324624355175698565062968851490520733702541893004 : Int) * (253504259741679374633631812822098775858585139015717418203526073206100144207145415624178934375206729299830443600656956385405609511530465 : Int) = (21861195397861003024599489160256281657078354953382969064505293423410986349788303986730649248710351397130125937702981041467405083786008 : Int) * 1 * 253504259741679374633631812822098775858585139015717418203526073206100144207145415624178934375206729299830443600656956385405609511530465 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G015082F03LogY * q11EdgeS000G015082F03LogH0)) = N3.frac (21861195397861003024599489160256281657078354953382969064505293423410986349788303986730649248710351397130125937702981041467405083786008) (253504259741679374633631812822098775858585139015717418203526073206100144207145415624178934375206729299830443600656956385405609511530465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1149024594487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (5296047804552913869286919053090449690966725356638167795830711605439467166769590605734786801141812669827841034474585154137024104618206594497664481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6085289181010178490991640288830847980295516069921471205191046011740728504722779647517418100851371211529053864739858793839844512241879096199868175749608316247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (49512966711 : Int) * (217083787048310622467331232462587855896168097308263933716181665647151469232349738915161136994901888013941634694592240829118961121 : Int) * (6085289181010178490991640288830847980295516069921471205191046011740728504722779647517418100851371211529053864739858793839844512241879096199868175749608316247 : Int) = (10748462321620816799012659997930715061899836074484280855291213333215942968076073347215914629229487757945342062530268271891062161442976243031 : Int) * 1149024594487 * 5296047804552913869286919053090449690966725356638167795830711605439467166769590605734786801141812669827841034474585154137024104618206594497664481 := rfl
  have hBridge31 : (q11EdgeS000G015082F03LogY * q11EdgeS000G015082F03LogP6) = N3.frac (10748462321620816799012659997930715061899836074484280855291213333215942968076073347215914629229487757945342062530268271891062161442976243031) (6085289181010178490991640288830847980295516069921471205191046011740728504722779647517418100851371211529053864739858793839844512241879096199868175749608316247) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1149024594487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1149024594487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1320257518736014790793169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (49512966711 : Int) * (49512966711 : Int) * (1320257518736014790793169 : Int) = (2451533872524594157521 : Int) * 1149024594487 * 1149024594487 := rfl
  have hBridge36 : (q11EdgeS000G015082F03LogY * q11EdgeS000G015082F03LogY) = N3.frac (2451533872524594157521) (1320257518736014790793169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G015082F03LogY ^ 2) = (q11EdgeS000G015082F03LogY * q11EdgeS000G015082F03LogY) := pow_two q11EdgeS000G015082F03LogY
  have hBridge38 : (q11EdgeS000G015082F03LogY ^ 2) = N3.frac (2451533872524594157521) (1320257518736014790793169) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1320257518736014790793169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1320257518736014790793169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1320257518736014790793169 - (2451533872524594157521 : Int) * 1) * (1320257518736014790793169 : Int) = (1317805984863490196635648 : Int) * 1 * 1320257518736014790793169 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G015082F03LogY ^ 2)) = N3.frac (1317805984863490196635648) (1320257518736014790793169) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (6085289181010178490991640288830847980295516069921471205191046011740728504722779647517418100851371211529053864739858793839844512241879096199868175749608316247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1320257518736014790793169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6073989648654069403525362161046561229785934793138463207453894475295641411445815773928681796530873248032385022976021509698024823515089056079704915592844673024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1317805984863490196635648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (10748462321620816799012659997930715061899836074484280855291213333215942968076073347215914629229487757945342062530268271891062161442976243031 : Int) * 1320257518736014790793169 * (6073989648654069403525362161046561229785934793138463207453894475295641411445815773928681796530873248032385022976021509698024823515089056079704915592844673024 : Int) = (10748462321620816799012659997930715061899836074484280855291213333215942968076073347215914629229487757945342062530268271891062161442976243031 : Int) * 6085289181010178490991640288830847980295516069921471205191046011740728504722779647517418100851371211529053864739858793839844512241879096199868175749608316247 * (1317805984863490196635648 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G015082F03LogY * q11EdgeS000G015082F03LogP6) / ((1 : Rat) - (q11EdgeS000G015082F03LogY ^ 2))) = N3.frac (10748462321620816799012659997930715061899836074484280855291213333215942968076073347215914629229487757945342062530268271891062161442976243031) (6073989648654069403525362161046561229785934793138463207453894475295641411445815773928681796530873248032385022976021509698024823515089056079704915592844673024) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6073989648654069403525362161046561229785934793138463207453894475295641411445815773928681796530873248032385022976021509698024823515089056079704915592844673024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3036994824327034701762681080523280614892967396569231603726947237647820705722907886964340898265436624016192511488010754849012411757544528039852457796422336512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (10748462321620816799012659997930715061899836074484280855291213333215942968076073347215914629229487757945342062530268271891062161442976243031 : Int) * (3036994824327034701762681080523280614892967396569231603726947237647820705722907886964340898265436624016192511488010754849012411757544528039852457796422336512 : Int) = (10748462321620816799012659997930715061899836074484280855291213333215942968076073347215914629229487757945342062530268271891062161442976243031 : Int) * 1 * 6073989648654069403525362161046561229785934793138463207453894475295641411445815773928681796530873248032385022976021509698024823515089056079704915592844673024 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G015082F03LogY * q11EdgeS000G015082F03LogP6) / ((1 : Rat) - (q11EdgeS000G015082F03LogY ^ 2)))) = N3.frac (10748462321620816799012659997930715061899836074484280855291213333215942968076073347215914629229487757945342062530268271891062161442976243031) (3036994824327034701762681080523280614892967396569231603726947237647820705722907886964340898265436624016192511488010754849012411757544528039852457796422336512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS000G015082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G015082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G015082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G015082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1198537561199 : Int) * 549755813888 - (599268780599 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS000G015082F03LogUp - q11EdgeS000G015082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1198537561198 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (599268780599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1198537561198 : Int) = (1 : Int) * 1099511627776 * (599268780599 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G015082F03LogUp - q11EdgeS000G015082F03LogDown) / q11EdgeS000G015082F03LogDown) = N3.frac (1) (1198537561198) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (253504259741679374633631812822098775858585139015717418203526073206100144207145415624178934375206729299830443600656956385405609511530465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (3036994824327034701762681080523280614892967396569231603726947237647820705722907886964340898265436624016192511488010754849012411757544528039852457796422336512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (167034715337986908596947459428780433819113206811307738204982098070630138814759933783038749404599014320890588131840591516695682646664949042191885178803228508160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((21861195397861003024599489160256281657078354953382969064505293423410986349788303986730649248710351397130125937702981041467405083786008 : Int) * 3036994824327034701762681080523280614892967396569231603726947237647820705722907886964340898265436624016192511488010754849012411757544528039852457796422336512 - (10748462321620816799012659997930715061899836074484280855291213333215942968076073347215914629229487757945342062530268271891062161442976243031 : Int) * 253504259741679374633631812822098775858585139015717418203526073206100144207145415624178934375206729299830443600656956385405609511530465) * (167034715337986908596947459428780433819113206811307738204982098070630138814759933783038749404599014320890588131840591516695682646664949042191885178803228508160 : Int) = (14404407065785708658258885627583285808482440243052919648361381234877769701096600909453676753533701365831874490457974992715736431682855523155741908974294839887 : Int) * 253504259741679374633631812822098775858585139015717418203526073206100144207145415624178934375206729299830443600656956385405609511530465 * 3036994824327034701762681080523280614892967396569231603726947237647820705722907886964340898265436624016192511488010754849012411757544528039852457796422336512 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G015082F03LogY * q11EdgeS000G015082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G015082F03LogY * q11EdgeS000G015082F03LogP6) / ((1 : Rat) - (q11EdgeS000G015082F03LogY ^ 2))))) = N3.frac (14404407065785708658258885627583285808482440243052919648361381234877769701096600909453676753533701365831874490457974992715736431682855523155741908974294839887) (167034715337986908596947459428780433819113206811307738204982098070630138814759933783038749404599014320890588131840591516695682646664949042191885178803228508160) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G015082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (167034715337986908596947459428780433819113206811307738204982098070630138814759933783038749404599014320890588131840591516695682646664949042191885178803228508160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3185934359321344539584111393523796726591362129427103771304742776310541893286894488964819896785717283647357714306651907285607960637377720683896735740723200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((14404407065785708658258885627583285808482440243052919648361381234877769701096600909453676753533701365831874490457974992715736431682855523155741908974294839887 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 167034715337986908596947459428780433819113206811307738204982098070630138814759933783038749404599014320890588131840591516695682646664949042191885178803228508160) * (3185934359321344539584111393523796726591362129427103771304742776310541893286894488964819896785717283647357714306651907285607960637377720683896735740723200000000000000000000 : Int) = (11316349354297239271722150850768400975621409563105027234567899978514805656221727605761259946818284031136533808416620608936240257032755496891498278324583579791605104976673747 : Int) * 167034715337986908596947459428780433819113206811307738204982098070630138814759933783038749404599014320890588131840591516695682646664949042191885178803228508160 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G015082F03LogY * q11EdgeS000G015082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G015082F03LogY * q11EdgeS000G015082F03LogP6) / ((1 : Rat) - (q11EdgeS000G015082F03LogY ^ 2))))) + ((q11EdgeS000G015082F03LogK : Rat) * L2.lo)) = N3.frac (11316349354297239271722150850768400975621409563105027234567899978514805656221727605761259946818284031136533808416620608936240257032755496891498278324583579791605104976673747) (3185934359321344539584111393523796726591362129427103771304742776310541893286894488964819896785717283647357714306651907285607960637377720683896735740723200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (253504259741679374633631812822098775858585139015717418203526073206100144207145415624178934375206729299830443600656956385405609511530465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (3036994824327034701762681080523280614892967396569231603726947237647820705722907886964340898265436624016192511488010754849012411757544528039852457796422336512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (167034715337986908596947459428780433819113206811307738204982098070630138814759933783038749404599014320890588131840591516695682646664949042191885178803228508160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((21861195397861003024599489160256281657078354953382969064505293423410986349788303986730649248710351397130125937702981041467405083786008 : Int) * 3036994824327034701762681080523280614892967396569231603726947237647820705722907886964340898265436624016192511488010754849012411757544528039852457796422336512 + (10748462321620816799012659997930715061899836074484280855291213333215942968076073347215914629229487757945342062530268271891062161442976243031 : Int) * 253504259741679374633631812822098775858585139015717418203526073206100144207145415624178934375206729299830443600656956385405609511530465) * (167034715337986908596947459428780433819113206811307738204982098070630138814759933783038749404599014320890588131840591516695682646664949042191885178803228508160 : Int) = (14404407065785709840589741005873133699875040015431576457343349428148663783130067563207403241901769559582483705701628366703363310012365431172579667701681573297 : Int) * 253504259741679374633631812822098775858585139015717418203526073206100144207145415624178934375206729299830443600656956385405609511530465 * 3036994824327034701762681080523280614892967396569231603726947237647820705722907886964340898265436624016192511488010754849012411757544528039852457796422336512 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G015082F03LogY * q11EdgeS000G015082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G015082F03LogY * q11EdgeS000G015082F03LogP6) / ((1 : Rat) - (q11EdgeS000G015082F03LogY ^ 2))))) = N3.frac (14404407065785709840589741005873133699875040015431576457343349428148663783130067563207403241901769559582483705701628366703363310012365431172579667701681573297) (167034715337986908596947459428780433819113206811307738204982098070630138814759933783038749404599014320890588131840591516695682646664949042191885178803228508160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (167034715337986908596947459428780433819113206811307738204982098070630138814759933783038749404599014320890588131840591516695682646664949042191885178803228508160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1198537561198 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (167034715337986908596947459428780433819113206811307738204982098070630138814759933783038749404599014320890588131840591516695682646664949042191885178803228508160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((14404407065785709840589741005873133699875040015431576457343349428148663783130067563207403241901769559582483705701628366703363310012365431172579667701681573297 : Int) * 1198537561198 + (1 : Int) * 167034715337986908596947459428780433819113206811307738204982098070630138814759933783038749404599014320890588131840591516695682646664949042191885178803228508160) * (167034715337986908596947459428780433819113206811307738204982098070630138814759933783038749404599014320890588131840591516695682646664949042191885178803228508160 : Int) = (14404407065925075281228102903110788818950381802106041416435076780617361326336915817552436638333408081181670021936111148605442556321513010634591812608263671217 : Int) * 167034715337986908596947459428780433819113206811307738204982098070630138814759933783038749404599014320890588131840591516695682646664949042191885178803228508160 * 1198537561198 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G015082F03LogY * q11EdgeS000G015082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G015082F03LogY * q11EdgeS000G015082F03LogP6) / ((1 : Rat) - (q11EdgeS000G015082F03LogY ^ 2))))) + ((q11EdgeS000G015082F03LogUp - q11EdgeS000G015082F03LogDown) / q11EdgeS000G015082F03LogDown)) = N3.frac (14404407065925075281228102903110788818950381802106041416435076780617361326336915817552436638333408081181670021936111148605442556321513010634591812608263671217) (167034715337986908596947459428780433819113206811307738204982098070630138814759933783038749404599014320890588131840591516695682646664949042191885178803228508160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G015082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (167034715337986908596947459428780433819113206811307738204982098070630138814759933783038749404599014320890588131840591516695682646664949042191885178803228508160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (3185934359321344539584111393523796726591362129427103771304742776310541893286894488964819896785717283647357714306651907285607960637377720683896735740723200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((14404407065925075281228102903110788818950381802106041416435076780617361326336915817552436638333408081181670021936111148605442556321513010634591812608263671217 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 167034715337986908596947459428780433819113206811307738204982098070630138814759933783038749404599014320890588131840591516695682646664949042191885178803228508160) * (3185934359321344539584111393523796726591362129427103771304742776310541893286894488964819896785717283647357714306651907285607960637377720683896735740723200000000000000000000 : Int) = (11316349354299897479115880839862514088136910182157857433564811248271048986533793214710003968784712909620591984047211643396196599068008267221208825139831946653729727815533613 : Int) * 167034715337986908596947459428780433819113206811307738204982098070630138814759933783038749404599014320890588131840591516695682646664949042191885178803228508160 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G015082F03LogY * q11EdgeS000G015082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G015082F03LogY * q11EdgeS000G015082F03LogP6) / ((1 : Rat) - (q11EdgeS000G015082F03LogY ^ 2))))) + ((q11EdgeS000G015082F03LogUp - q11EdgeS000G015082F03LogDown) / q11EdgeS000G015082F03LogDown)) + ((q11EdgeS000G015082F03LogK : Rat) * L2.hi)) = N3.frac (11316349354299897479115880839862514088136910182157857433564811248271048986533793214710003968784712909620591984047211643396196599068008267221208825139831946653729727815533613) (3185934359321344539584111393523796726591362129427103771304742776310541893286894488964819896785717283647357714306651907285607960637377720683896735740723200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (3185934359321344539584111393523796726591362129427103771304742776310541893286894488964819896785717283647357714306651907285607960637377720683896735740723200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3905434417574 : Int) * 3185934359321344539584111393523796726591362129427103771304742776310541893286894488964819896785717283647357714306651907285607960637377720683896735740723200000000000000000000 ≤ (11316349354297239271722150850768400975621409563105027234567899978514805656221727605761259946818284031136533808416620608936240257032755496891498278324583579791605104976673747 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 94042336915580373241232665658445606720064153366482710524450423413542791926355987708092810893525617380076140589283783170451744025078947833289828479391032693910074055196672 rfl
  have hInt114 : (11316349354297239271722150850768400975621409563105027234567899978514805656221727605761259946818284031136533808416620608936240257032755496891498278324583579791605104976673747 : Int) * 1099511627776 < ((3905434417574 : Int)+1) * 3185934359321344539584111393523796726591362129427103771304742776310541893286894488964819896785717283647357714306651907285607960637377720683896735740723200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3091892022405764166342878727865351119871297976060621060780292352896999101360538501256727085892191666267281573717368124115156216612298772850606907261332167306089925944803327 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G015082F03LogY * q11EdgeS000G015082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G015082F03LogY * q11EdgeS000G015082F03LogP6) / ((1 : Rat) - (q11EdgeS000G015082F03LogY ^ 2))))) + ((q11EdgeS000G015082F03LogK : Rat) * L2.lo))) = N3.frac (3905434417574) 1099511627776 := root129_rdn_cert (3905434417574 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (3185934359321344539584111393523796726591362129427103771304742776310541893286894488964819896785717283647357714306651907285607960637377720683896735740723200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3905434417575 : Int)-1) * 3185934359321344539584111393523796726591362129427103771304742776310541893286894488964819896785717283647357714306651907285607960637377720683896735740723200000000000000000000 < (11316349354299897479115880839862514088136910182157857433564811248271048986533793214710003968784712909620591984047211643396196599068008267221208825139831946653729727815533613 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3016772275361839218336268666642369293033075592190395316450593273576042540068567730765409418634433571252119700607590504245838024858598491582074414779652452018787487672434687 rfl
  have hInt118 : (11316349354299897479115880839862514088136910182157857433564811248271048986533793214710003968784712909620591984047211643396196599068008267221208825139831946653729727815533613 : Int) * 1099511627776 ≤ (3905434417575 : Int) * 3185934359321344539584111393523796726591362129427103771304742776310541893286894488964819896785717283647357714306651907285607960637377720683896735740723200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 169162083959505321247842726881427433558286537236708454854149502734499353218326758199410478151283712395238013699061403039769935778779229101822320961070747981212512327565312 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G015082F03LogY * q11EdgeS000G015082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G015082F03LogY * q11EdgeS000G015082F03LogP6) / ((1 : Rat) - (q11EdgeS000G015082F03LogY ^ 2))))) + ((q11EdgeS000G015082F03LogUp - q11EdgeS000G015082F03LogDown) / q11EdgeS000G015082F03LogDown)) + ((q11EdgeS000G015082F03LogK : Rat) * L2.hi))) = N3.frac (3905434417575) 1099511627776 := root129_rup_cert (3905434417575 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G015082F03LogPositive.lo = N3.frac (1952717208787) (549755813888) := rfl
  have hBridge121 : q11EdgeS000G015082F03LogPositive.hi = N3.frac (3905434417575) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3905434417574 : Int) * 549755813888 = (1952717208787 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G015082F03LogY * q11EdgeS000G015082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G015082F03LogY * q11EdgeS000G015082F03LogP6) / ((1 : Rat) - (q11EdgeS000G015082F03LogY ^ 2))))) + ((q11EdgeS000G015082F03LogK : Rat) * L2.lo))) = q11EdgeS000G015082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3905434417575 : Int) * 1099511627776 = (3905434417575 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G015082F03LogY * q11EdgeS000G015082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G015082F03LogY * q11EdgeS000G015082F03LogP6) / ((1 : Rat) - (q11EdgeS000G015082F03LogY ^ 2))))) + ((q11EdgeS000G015082F03LogUp - q11EdgeS000G015082F03LogDown) / q11EdgeS000G015082F03LogDown)) + ((q11EdgeS000G015082F03LogK : Rat) * L2.hi))) = q11EdgeS000G015082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G015082F03LogValue : QI := ⟨((1952717208787 : Rat) / 549755813888), ((3905434417575 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G015082F03LogValue_exact : logI q11EdgeS000G015082F03LogArgument = q11EdgeS000G015082F03LogValue := by
  refine q11LogI082_exact q11EdgeS000G015082F03LogArgument q11EdgeS000G015082F03LogK q11EdgeS000G015082F03LogPositive q11EdgeS000G015082F03LogValue q11EdgeS000G015082F03LogK_exact q11EdgeS000G015082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082F03LogArgument = N3.frac (872297389006948183361478308353721497372467241) (25007067809707036093241710360074456025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25007067809707036093241710360074456025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25007067809707036093241710360074456024999999 rfl
  have hInt7 : (0 : Int) * 25007067809707036093241710360074456025000000 < (872297389006948183361478308353721497372467241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 872297389006948183361478308353721497372467240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G015082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G015082F03LogPositive.lo = N3.frac (1952717208787) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G015082F03LogPositive.hi = N3.frac (3905434417575) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G015082F03LogValue.lo = N3.frac (1952717208787) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G015082F03LogValue.hi = N3.frac (3905434417575) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1952717208787 : Int) * 549755813888 = (1952717208787 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G015082F03LogPositive.lo = q11EdgeS000G015082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3905434417575 : Int) * 1099511627776 = (3905434417575 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G015082F03LogPositive.hi = q11EdgeS000G015082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G015082F03AtanMagnitude : Rat := ((29534367407583624410829 : Rat) / 136128030950000000000)
def q11EdgeS000G015082F03AtanReduced : Rat := ((136128030950000000000 : Rat) / 29534367407583624410829)
def q11EdgeS000G015082F03AtanRatio : Rat := ((136128030950000000000 : Rat) / 29534367407583624410829)
def q11EdgeS000G015082F03AtanDown : Rat := ((5067802903 : Rat) / 1099511627776)
def q11EdgeS000G015082F03AtanUp : Rat := ((633475363 : Rat) / 137438953472)
def q11EdgeS000G015082F03AtanIndex : Nat := 0
theorem q11EdgeS000G015082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G015082F03AtanArgument = q11EdgeS000G015082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G015082F03AtanArgument = N3.frac (29534367407583624410829) (136128030950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (136128030950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136128030949999999999 rfl
  have hInt5 : (0 : Int) * 136128030950000000000 ≤ (29534367407583624410829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29534367407583624410829 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G015082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G015082F03AtanMagnitude = N3.frac (29534367407583624410829) (136128030950000000000) := rfl
  have hInt8 : (136128030950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (136128030950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29534367407583624410829 : Int) * 136128030950000000000 = (29534367407583624410829 : Int) * 136128030950000000000 := rfl
  have hBridge11 : q11EdgeS000G015082F03AtanArgument = q11EdgeS000G015082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G015082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G015082F03AtanMagnitude = q11EdgeS000G015082F03AtanReduced := by
  have hBridge1 : q11EdgeS000G015082F03AtanMagnitude = N3.frac (29534367407583624410829) (136128030950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (136128030950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136128030949999999999 rfl
  have hInt5 : (1 : Int) * 136128030950000000000 < (29534367407583624410829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29398239376633624410828 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G015082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (136128030950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29534367407583624410829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29534367407583624410829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 136128030950000000000 * (29534367407583624410829 : Int) = (136128030950000000000 : Int) * 1 * (29534367407583624410829 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G015082F03AtanMagnitude) = N3.frac (136128030950000000000) (29534367407583624410829) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G015082F03AtanReduced = N3.frac (136128030950000000000) (29534367407583624410829) := rfl
  have hInt14 : (29534367407583624410829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (29534367407583624410829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (136128030950000000000 : Int) * 29534367407583624410829 = (136128030950000000000 : Int) * 29534367407583624410829 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G015082F03AtanMagnitude) = q11EdgeS000G015082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G015082F03AtanIndex_exact : atIdx q11EdgeS000G015082F03AtanReduced = q11EdgeS000G015082F03AtanIndex := by
  have hBridge1 : q11EdgeS000G015082F03AtanReduced = N3.frac (136128030950000000000) (29534367407583624410829) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (29534367407583624410829 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29534367407583624410828 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (136128030950000000000 : Int) * 8 < (1 : Int) * 29534367407583624410829 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28445343159983624410828 rfl
  have hBridge13 : q11EdgeS000G015082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G015082F03AtanIndex]
theorem q11EdgeS000G015082F03AtanRatio_exact : (q11EdgeS000G015082F03AtanReduced - (q11EdgeS000G015082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G015082F03AtanReduced * ((q11EdgeS000G015082F03AtanIndex : Rat) / 4)) = q11EdgeS000G015082F03AtanRatio := by
  have hBridge1 : q11EdgeS000G015082F03AtanReduced = N3.frac (136128030950000000000) (29534367407583624410829) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G015082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G015082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G015082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G015082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (29534367407583624410829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29534367407583624410829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((136128030950000000000 : Int) * 1 - (0 : Int) * 29534367407583624410829) * (29534367407583624410829 : Int) = (136128030950000000000 : Int) * 29534367407583624410829 * 1 := rfl
  have hBridge16 : (q11EdgeS000G015082F03AtanReduced - ((q11EdgeS000G015082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (136128030950000000000) (29534367407583624410829) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (29534367407583624410829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (136128030950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 29534367407583624410829 * 1 := rfl
  have hBridge22 : (q11EdgeS000G015082F03AtanReduced * ((q11EdgeS000G015082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G015082F03AtanReduced * ((q11EdgeS000G015082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (29534367407583624410829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29534367407583624410829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (136128030950000000000 : Int) * 1 * (29534367407583624410829 : Int) = (136128030950000000000 : Int) * 29534367407583624410829 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G015082F03AtanReduced - ((q11EdgeS000G015082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G015082F03AtanReduced * ((q11EdgeS000G015082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (136128030950000000000) (29534367407583624410829) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G015082F03AtanRatio = N3.frac (136128030950000000000) (29534367407583624410829) := rfl
  have hInt35 : (29534367407583624410829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (29534367407583624410829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (136128030950000000000 : Int) * 29534367407583624410829 = (136128030950000000000 : Int) * 29534367407583624410829 := rfl
  have hBridge38 : ((q11EdgeS000G015082F03AtanReduced - ((q11EdgeS000G015082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G015082F03AtanReduced * ((q11EdgeS000G015082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G015082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G015082F03AtanDown_exact : rdn q11EdgeS000G015082F03AtanRatio = q11EdgeS000G015082F03AtanDown := by
  have hBridge1 : q11EdgeS000G015082F03AtanRatio = N3.frac (136128030950000000000) (29534367407583624410829) := rfl
  have hInt2 : 0 < (29534367407583624410829 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (5067802903 : Int) * 29534367407583624410829 ≤ (136128030950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9355331662739129163413 rfl
  have hInt4 : (136128030950000000000 : Int) * 1099511627776 < ((5067802903 : Int)+1) * 29534367407583624410829 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20179035744844495247415 rfl
  have hBridge5 : (rdn q11EdgeS000G015082F03AtanRatio) = N3.frac (5067802903) 1099511627776 := root129_rdn_cert (5067802903 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G015082F03AtanDown = N3.frac (5067802903) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5067802903 : Int) * 1099511627776 = (5067802903 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G015082F03AtanRatio) = q11EdgeS000G015082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G015082F03AtanUp_exact : rup q11EdgeS000G015082F03AtanRatio = q11EdgeS000G015082F03AtanUp := by
  have hBridge1 : q11EdgeS000G015082F03AtanRatio = N3.frac (136128030950000000000) (29534367407583624410829) := rfl
  have hInt2 : 0 < (29534367407583624410829 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((5067802904 : Int)-1) * 29534367407583624410829 < (136128030950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9355331662739129163412 rfl
  have hInt4 : (136128030950000000000 : Int) * 1099511627776 ≤ (5067802904 : Int) * 29534367407583624410829 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20179035744844495247416 rfl
  have hBridge5 : (rup q11EdgeS000G015082F03AtanRatio) = N3.frac (5067802904) 1099511627776 := root129_rup_cert (5067802904 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G015082F03AtanUp = N3.frac (633475363) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5067802904 : Int) * 137438953472 = (633475363 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G015082F03AtanRatio) = q11EdgeS000G015082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G015082F03AtanH0 : Rat := ((8947432467669709989873824437204047290433517879304047850466293174592914479663416897377287447937947543932616278404982811135573 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G015082F03AtanH1 : Rat := ((2467033580515753499621623035710113988299709610113451382984398470737123728569415990372706223499309563 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G015082F03AtanH2 : Rat := ((1224406436274249651499981238742390087145092907872407838320486486517100626613 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G015082F03AtanH3 : Rat := ((144686271411283583574498413618842104966251295606559 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G015082F03AtanH4 : Rat := ((13297952872124548024721255 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G015082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G015082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G015082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G015082F03AtanP1 : Rat := ((25682626263655227409 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G015082F03AtanP2 : Rat := ((659597291798593266494671008091504853281 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G015082F03AtanP3 : Rat := ((16940190729782412157019604797805717849005787078829234778929 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G015082F03AtanP4 : Rat := ((435068587348038592019203331037419990814314105061314871519181892669977336464961 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G015082F03AtanP5 : Rat := ((11173703927916114328155279177919476368688740173605133375762490714358688578443660300131400615316049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G015082F03AtanP6 : Rat := ((286970061961405973778812971717516752811113137766707029779401093401782366677131088303896704584821580077509427502387041 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G015082F03AtanH6_exact : hsum (-q11EdgeS000G015082F03AtanDown ^ 2) 6 0 = q11EdgeS000G015082F03AtanH6 := by
  have hBridge1 : q11EdgeS000G015082F03AtanDown = N3.frac (5067802903) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5067802903 : Int) * (5067802903 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (25682626263655227409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G015082F03AtanDown * q11EdgeS000G015082F03AtanDown) = N3.frac (25682626263655227409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082F03AtanDown ^ 2) = (q11EdgeS000G015082F03AtanDown * q11EdgeS000G015082F03AtanDown) := pow_two q11EdgeS000G015082F03AtanDown
  have hBridge8 : (q11EdgeS000G015082F03AtanDown ^ 2) = N3.frac (25682626263655227409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082F03AtanDown ^ 2)) = N3.frac (-25682626263655227409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25682626263655227409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G015082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G015082F03AtanH5_exact : hsum (-q11EdgeS000G015082F03AtanDown ^ 2) 5 1 = q11EdgeS000G015082F03AtanH5 := by
  have hBridge1 : q11EdgeS000G015082F03AtanDown = N3.frac (5067802903) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5067802903 : Int) * (5067802903 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (25682626263655227409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G015082F03AtanDown * q11EdgeS000G015082F03AtanDown) = N3.frac (25682626263655227409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082F03AtanDown ^ 2) = (q11EdgeS000G015082F03AtanDown * q11EdgeS000G015082F03AtanDown) := pow_two q11EdgeS000G015082F03AtanDown
  have hBridge8 : (q11EdgeS000G015082F03AtanDown ^ 2) = N3.frac (25682626263655227409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082F03AtanDown ^ 2)) = N3.frac (-25682626263655227409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25682626263655227409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-25682626263655227409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G015082F03AtanDown ^ 2)) * q11EdgeS000G015082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G015082F03AtanDown ^ 2)) * q11EdgeS000G015082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G015082F03AtanDown ^ 2)) * q11EdgeS000G015082F03AtanH6)) = q11EdgeS000G015082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082F03AtanDown ^ 2) 5 0 q11EdgeS000G015082F03AtanH6 q11EdgeS000G015082F03AtanH5 q11EdgeS000G015082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_32981664ade12835 : q11EdgeS000G015082F03AtanH4 = N3.frac (13297952872124548024721255) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G015082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082F03AtanH4_exact : hsum (-q11EdgeS000G015082F03AtanDown ^ 2) 4 2 = q11EdgeS000G015082F03AtanH4 := by
  have hBridge1 : q11EdgeS000G015082F03AtanDown = N3.frac (5067802903) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5067802903 : Int) * (5067802903 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (25682626263655227409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G015082F03AtanDown * q11EdgeS000G015082F03AtanDown) = N3.frac (25682626263655227409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082F03AtanDown ^ 2) = (q11EdgeS000G015082F03AtanDown * q11EdgeS000G015082F03AtanDown) := pow_two q11EdgeS000G015082F03AtanDown
  have hBridge8 : (q11EdgeS000G015082F03AtanDown ^ 2) = N3.frac (25682626263655227409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082F03AtanDown ^ 2)) = N3.frac (-25682626263655227409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25682626263655227409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082F03AtanH4 = N3.frac (13297952872124548024721255) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_32981664ade12835
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-25682626263655227409 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-25682626263655227409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G015082F03AtanDown ^ 2)) * q11EdgeS000G015082F03AtanH5) = N3.frac (-25682626263655227409) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-25682626263655227409 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297952872124548024721255 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G015082F03AtanDown ^ 2)) * q11EdgeS000G015082F03AtanH5)) = N3.frac (13297952872124548024721255) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297952872124548024721255 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297952872124548024721255 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G015082F03AtanDown ^ 2)) * q11EdgeS000G015082F03AtanH5)) = q11EdgeS000G015082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082F03AtanDown ^ 2) 4 1 q11EdgeS000G015082F03AtanH5 q11EdgeS000G015082F03AtanH4 q11EdgeS000G015082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_44de8a0bd4056a16 : q11EdgeS000G015082F03AtanH3 = N3.frac (144686271411283583574498413618842104966251295606559) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G015082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082F03AtanH3_exact : hsum (-q11EdgeS000G015082F03AtanDown ^ 2) 3 3 = q11EdgeS000G015082F03AtanH3 := by
  have hBridge1 : q11EdgeS000G015082F03AtanDown = N3.frac (5067802903) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5067802903 : Int) * (5067802903 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (25682626263655227409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G015082F03AtanDown * q11EdgeS000G015082F03AtanDown) = N3.frac (25682626263655227409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082F03AtanDown ^ 2) = (q11EdgeS000G015082F03AtanDown * q11EdgeS000G015082F03AtanDown) := pow_two q11EdgeS000G015082F03AtanDown
  have hBridge8 : (q11EdgeS000G015082F03AtanDown ^ 2) = N3.frac (25682626263655227409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082F03AtanDown ^ 2)) = N3.frac (-25682626263655227409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25682626263655227409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082F03AtanH3 = N3.frac (144686271411283583574498413618842104966251295606559) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_44de8a0bd4056a16
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082F03AtanH4 = N3.frac (13297952872124548024721255) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_32981664ade12835
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-25682626263655227409 : Int) * (13297952872124548024721255 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-341526353686475380912117152844854240860878295 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G015082F03AtanDown ^ 2)) * q11EdgeS000G015082F03AtanH4) = N3.frac (-341526353686475380912117152844854240860878295) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-341526353686475380912117152844854240860878295 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144686271411283583574498413618842104966251295606559 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G015082F03AtanDown ^ 2)) * q11EdgeS000G015082F03AtanH4)) = N3.frac (144686271411283583574498413618842104966251295606559) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144686271411283583574498413618842104966251295606559 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144686271411283583574498413618842104966251295606559 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G015082F03AtanDown ^ 2)) * q11EdgeS000G015082F03AtanH4)) = q11EdgeS000G015082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082F03AtanDown ^ 2) 3 2 q11EdgeS000G015082F03AtanH4 q11EdgeS000G015082F03AtanH3 q11EdgeS000G015082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_941ec07e8f620c09 : q11EdgeS000G015082F03AtanH2 = N3.frac (1224406436274249651499981238742390087145092907872407838320486486517100626613) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G015082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082F03AtanH2_exact : hsum (-q11EdgeS000G015082F03AtanDown ^ 2) 2 4 = q11EdgeS000G015082F03AtanH2 := by
  have hBridge1 : q11EdgeS000G015082F03AtanDown = N3.frac (5067802903) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5067802903 : Int) * (5067802903 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (25682626263655227409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G015082F03AtanDown * q11EdgeS000G015082F03AtanDown) = N3.frac (25682626263655227409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082F03AtanDown ^ 2) = (q11EdgeS000G015082F03AtanDown * q11EdgeS000G015082F03AtanDown) := pow_two q11EdgeS000G015082F03AtanDown
  have hBridge8 : (q11EdgeS000G015082F03AtanDown ^ 2) = N3.frac (25682626263655227409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082F03AtanDown ^ 2)) = N3.frac (-25682626263655227409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25682626263655227409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082F03AtanH2 = N3.frac (1224406436274249651499981238742390087145092907872407838320486486517100626613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_941ec07e8f620c09
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082F03AtanH3 = N3.frac (144686271411283583574498413618842104966251295606559) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_44de8a0bd4056a16
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-25682626263655227409 : Int) * (144686271411283583574498413618842104966251295606559 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-3715923434137780248785854490488864670686532479219931557322195736975631 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G015082F03AtanDown ^ 2)) * q11EdgeS000G015082F03AtanH3) = N3.frac (-3715923434137780248785854490488864670686532479219931557322195736975631) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-3715923434137780248785854490488864670686532479219931557322195736975631 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224406436274249651499981238742390087145092907872407838320486486517100626613 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G015082F03AtanDown ^ 2)) * q11EdgeS000G015082F03AtanH3)) = N3.frac (1224406436274249651499981238742390087145092907872407838320486486517100626613) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224406436274249651499981238742390087145092907872407838320486486517100626613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224406436274249651499981238742390087145092907872407838320486486517100626613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G015082F03AtanDown ^ 2)) * q11EdgeS000G015082F03AtanH3)) = q11EdgeS000G015082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082F03AtanDown ^ 2) 2 3 q11EdgeS000G015082F03AtanH3 q11EdgeS000G015082F03AtanH2 q11EdgeS000G015082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a361e4ac10b82bcb : q11EdgeS000G015082F03AtanH1 = N3.frac (2467033580515753499621623035710113988299709610113451382984398470737123728569415990372706223499309563) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G015082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082F03AtanH1_exact : hsum (-q11EdgeS000G015082F03AtanDown ^ 2) 1 5 = q11EdgeS000G015082F03AtanH1 := by
  have hBridge1 : q11EdgeS000G015082F03AtanDown = N3.frac (5067802903) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5067802903 : Int) * (5067802903 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (25682626263655227409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G015082F03AtanDown * q11EdgeS000G015082F03AtanDown) = N3.frac (25682626263655227409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082F03AtanDown ^ 2) = (q11EdgeS000G015082F03AtanDown * q11EdgeS000G015082F03AtanDown) := pow_two q11EdgeS000G015082F03AtanDown
  have hBridge8 : (q11EdgeS000G015082F03AtanDown ^ 2) = N3.frac (25682626263655227409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082F03AtanDown ^ 2)) = N3.frac (-25682626263655227409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25682626263655227409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082F03AtanH1 = N3.frac (2467033580515753499621623035710113988299709610113451382984398470737123728569415990372706223499309563) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a361e4ac10b82bcb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082F03AtanH2 = N3.frac (1224406436274249651499981238742390087145092907872407838320486486517100626613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_941ec07e8f620c09
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-25682626263655227409 : Int) * (1224406436274249651499981238742390087145092907872407838320486486517100626613 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-31445972897645544627034915718704066414113208482566304434586297540054707223844903814986912435717 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G015082F03AtanDown ^ 2)) * q11EdgeS000G015082F03AtanH2) = N3.frac (-31445972897645544627034915718704066414113208482566304434586297540054707223844903814986912435717) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-31445972897645544627034915718704066414113208482566304434586297540054707223844903814986912435717 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2467033580515753499621623035710113988299709610113451382984398470737123728569415990372706223499309563 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G015082F03AtanDown ^ 2)) * q11EdgeS000G015082F03AtanH2)) = N3.frac (2467033580515753499621623035710113988299709610113451382984398470737123728569415990372706223499309563) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2467033580515753499621623035710113988299709610113451382984398470737123728569415990372706223499309563 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2467033580515753499621623035710113988299709610113451382984398470737123728569415990372706223499309563 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G015082F03AtanDown ^ 2)) * q11EdgeS000G015082F03AtanH2)) = q11EdgeS000G015082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082F03AtanDown ^ 2) 1 4 q11EdgeS000G015082F03AtanH2 q11EdgeS000G015082F03AtanH1 q11EdgeS000G015082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e164220fdc17b377 : q11EdgeS000G015082F03AtanH0 = N3.frac (8947432467669709989873824437204047290433517879304047850466293174592914479663416897377287447937947543932616278404982811135573) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G015082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082F03AtanH0_exact : hsum (-q11EdgeS000G015082F03AtanDown ^ 2) 0 6 = q11EdgeS000G015082F03AtanH0 := by
  have hBridge1 : q11EdgeS000G015082F03AtanDown = N3.frac (5067802903) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5067802903 : Int) * (5067802903 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (25682626263655227409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G015082F03AtanDown * q11EdgeS000G015082F03AtanDown) = N3.frac (25682626263655227409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082F03AtanDown ^ 2) = (q11EdgeS000G015082F03AtanDown * q11EdgeS000G015082F03AtanDown) := pow_two q11EdgeS000G015082F03AtanDown
  have hBridge8 : (q11EdgeS000G015082F03AtanDown ^ 2) = N3.frac (25682626263655227409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082F03AtanDown ^ 2)) = N3.frac (-25682626263655227409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25682626263655227409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082F03AtanH0 = N3.frac (8947432467669709989873824437204047290433517879304047850466293174592914479663416897377287447937947543932616278404982811135573) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e164220fdc17b377
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082F03AtanH1 = N3.frac (2467033580515753499621623035710113988299709610113451382984398470737123728569415990372706223499309563) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a361e4ac10b82bcb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-25682626263655227409 : Int) * (2467033580515753499621623035710113988299709610113451382984398470737123728569415990372706223499309563 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-63359901428273283935493786388854118912692849211621491941495820429530624937842014433701177730041992788212480587253412267 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G015082F03AtanDown ^ 2)) * q11EdgeS000G015082F03AtanH1) = N3.frac (-63359901428273283935493786388854118912692849211621491941495820429530624937842014433701177730041992788212480587253412267) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-63359901428273283935493786388854118912692849211621491941495820429530624937842014433701177730041992788212480587253412267 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947432467669709989873824437204047290433517879304047850466293174592914479663416897377287447937947543932616278404982811135573 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G015082F03AtanDown ^ 2)) * q11EdgeS000G015082F03AtanH1)) = N3.frac (8947432467669709989873824437204047290433517879304047850466293174592914479663416897377287447937947543932616278404982811135573) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947432467669709989873824437204047290433517879304047850466293174592914479663416897377287447937947543932616278404982811135573 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947432467669709989873824437204047290433517879304047850466293174592914479663416897377287447937947543932616278404982811135573 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G015082F03AtanDown ^ 2)) * q11EdgeS000G015082F03AtanH1)) = q11EdgeS000G015082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082F03AtanDown ^ 2) 0 5 q11EdgeS000G015082F03AtanH1 q11EdgeS000G015082F03AtanH0 q11EdgeS000G015082F03AtanH1_exact hBridge33
theorem q11EdgeS000G015082F03AtanP0_exact : (q11EdgeS000G015082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G015082F03AtanP0 := by
  have hBridge1 : q11EdgeS000G015082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G015082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ecf505d830b47257 : q11EdgeS000G015082F03AtanP1 = N3.frac (25682626263655227409) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G015082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082F03AtanP1_exact : (q11EdgeS000G015082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G015082F03AtanP1 := by
  have hBridge1 : q11EdgeS000G015082F03AtanP1 = N3.frac (25682626263655227409) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ecf505d830b47257
  have hBridge2 : q11EdgeS000G015082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G015082F03AtanDown = N3.frac (5067802903) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5067802903 : Int) * (5067802903 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (25682626263655227409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G015082F03AtanDown * q11EdgeS000G015082F03AtanDown) = N3.frac (25682626263655227409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082F03AtanDown ^ 2) = (q11EdgeS000G015082F03AtanDown * q11EdgeS000G015082F03AtanDown) := pow_two q11EdgeS000G015082F03AtanDown
  have hBridge10 : (q11EdgeS000G015082F03AtanDown ^ 2) = N3.frac (25682626263655227409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (25682626263655227409 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (25682626263655227409 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082F03AtanP0 * (q11EdgeS000G015082F03AtanDown ^ 2)) = N3.frac (25682626263655227409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25682626263655227409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (25682626263655227409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082F03AtanP0 * (q11EdgeS000G015082F03AtanDown ^ 2)) = q11EdgeS000G015082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082F03AtanDown ^ 2) 0 q11EdgeS000G015082F03AtanP0 q11EdgeS000G015082F03AtanP1 q11EdgeS000G015082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ee1243a47f0e2d68 : q11EdgeS000G015082F03AtanP2 = N3.frac (659597291798593266494671008091504853281) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G015082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082F03AtanP2_exact : (q11EdgeS000G015082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G015082F03AtanP2 := by
  have hBridge1 : q11EdgeS000G015082F03AtanP2 = N3.frac (659597291798593266494671008091504853281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ee1243a47f0e2d68
  have hBridge2 : q11EdgeS000G015082F03AtanP1 = N3.frac (25682626263655227409) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ecf505d830b47257
  have hBridge3 : q11EdgeS000G015082F03AtanDown = N3.frac (5067802903) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5067802903 : Int) * (5067802903 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (25682626263655227409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G015082F03AtanDown * q11EdgeS000G015082F03AtanDown) = N3.frac (25682626263655227409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082F03AtanDown ^ 2) = (q11EdgeS000G015082F03AtanDown * q11EdgeS000G015082F03AtanDown) := pow_two q11EdgeS000G015082F03AtanDown
  have hBridge10 : (q11EdgeS000G015082F03AtanDown ^ 2) = N3.frac (25682626263655227409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25682626263655227409 : Int) * (25682626263655227409 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (659597291798593266494671008091504853281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082F03AtanP1 * (q11EdgeS000G015082F03AtanDown ^ 2)) = N3.frac (659597291798593266494671008091504853281) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (659597291798593266494671008091504853281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (659597291798593266494671008091504853281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082F03AtanP1 * (q11EdgeS000G015082F03AtanDown ^ 2)) = q11EdgeS000G015082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082F03AtanDown ^ 2) 1 q11EdgeS000G015082F03AtanP1 q11EdgeS000G015082F03AtanP2 q11EdgeS000G015082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4202f897e1970917 : q11EdgeS000G015082F03AtanP3 = N3.frac (16940190729782412157019604797805717849005787078829234778929) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G015082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082F03AtanP3_exact : (q11EdgeS000G015082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G015082F03AtanP3 := by
  have hBridge1 : q11EdgeS000G015082F03AtanP3 = N3.frac (16940190729782412157019604797805717849005787078829234778929) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4202f897e1970917
  have hBridge2 : q11EdgeS000G015082F03AtanP2 = N3.frac (659597291798593266494671008091504853281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ee1243a47f0e2d68
  have hBridge3 : q11EdgeS000G015082F03AtanDown = N3.frac (5067802903) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5067802903 : Int) * (5067802903 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (25682626263655227409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G015082F03AtanDown * q11EdgeS000G015082F03AtanDown) = N3.frac (25682626263655227409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082F03AtanDown ^ 2) = (q11EdgeS000G015082F03AtanDown * q11EdgeS000G015082F03AtanDown) := pow_two q11EdgeS000G015082F03AtanDown
  have hBridge10 : (q11EdgeS000G015082F03AtanDown ^ 2) = N3.frac (25682626263655227409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (659597291798593266494671008091504853281 : Int) * (25682626263655227409 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (16940190729782412157019604797805717849005787078829234778929 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082F03AtanP2 * (q11EdgeS000G015082F03AtanDown ^ 2)) = N3.frac (16940190729782412157019604797805717849005787078829234778929) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16940190729782412157019604797805717849005787078829234778929 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (16940190729782412157019604797805717849005787078829234778929 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082F03AtanP2 * (q11EdgeS000G015082F03AtanDown ^ 2)) = q11EdgeS000G015082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082F03AtanDown ^ 2) 2 q11EdgeS000G015082F03AtanP2 q11EdgeS000G015082F03AtanP3 q11EdgeS000G015082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a3e7fa848a876fde : q11EdgeS000G015082F03AtanP4 = N3.frac (435068587348038592019203331037419990814314105061314871519181892669977336464961) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G015082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082F03AtanP4_exact : (q11EdgeS000G015082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G015082F03AtanP4 := by
  have hBridge1 : q11EdgeS000G015082F03AtanP4 = N3.frac (435068587348038592019203331037419990814314105061314871519181892669977336464961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a3e7fa848a876fde
  have hBridge2 : q11EdgeS000G015082F03AtanP3 = N3.frac (16940190729782412157019604797805717849005787078829234778929) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4202f897e1970917
  have hBridge3 : q11EdgeS000G015082F03AtanDown = N3.frac (5067802903) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5067802903 : Int) * (5067802903 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (25682626263655227409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G015082F03AtanDown * q11EdgeS000G015082F03AtanDown) = N3.frac (25682626263655227409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082F03AtanDown ^ 2) = (q11EdgeS000G015082F03AtanDown * q11EdgeS000G015082F03AtanDown) := pow_two q11EdgeS000G015082F03AtanDown
  have hBridge10 : (q11EdgeS000G015082F03AtanDown ^ 2) = N3.frac (25682626263655227409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16940190729782412157019604797805717849005787078829234778929 : Int) * (25682626263655227409 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (435068587348038592019203331037419990814314105061314871519181892669977336464961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082F03AtanP3 * (q11EdgeS000G015082F03AtanDown ^ 2)) = N3.frac (435068587348038592019203331037419990814314105061314871519181892669977336464961) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (435068587348038592019203331037419990814314105061314871519181892669977336464961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (435068587348038592019203331037419990814314105061314871519181892669977336464961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082F03AtanP3 * (q11EdgeS000G015082F03AtanDown ^ 2)) = q11EdgeS000G015082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082F03AtanDown ^ 2) 3 q11EdgeS000G015082F03AtanP3 q11EdgeS000G015082F03AtanP4 q11EdgeS000G015082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_da85240e1a65fc54 : q11EdgeS000G015082F03AtanP5 = N3.frac (11173703927916114328155279177919476368688740173605133375762490714358688578443660300131400615316049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G015082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082F03AtanP5_exact : (q11EdgeS000G015082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G015082F03AtanP5 := by
  have hBridge1 : q11EdgeS000G015082F03AtanP5 = N3.frac (11173703927916114328155279177919476368688740173605133375762490714358688578443660300131400615316049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_da85240e1a65fc54
  have hBridge2 : q11EdgeS000G015082F03AtanP4 = N3.frac (435068587348038592019203331037419990814314105061314871519181892669977336464961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a3e7fa848a876fde
  have hBridge3 : q11EdgeS000G015082F03AtanDown = N3.frac (5067802903) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5067802903 : Int) * (5067802903 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (25682626263655227409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G015082F03AtanDown * q11EdgeS000G015082F03AtanDown) = N3.frac (25682626263655227409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082F03AtanDown ^ 2) = (q11EdgeS000G015082F03AtanDown * q11EdgeS000G015082F03AtanDown) := pow_two q11EdgeS000G015082F03AtanDown
  have hBridge10 : (q11EdgeS000G015082F03AtanDown ^ 2) = N3.frac (25682626263655227409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (435068587348038592019203331037419990814314105061314871519181892669977336464961 : Int) * (25682626263655227409 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (11173703927916114328155279177919476368688740173605133375762490714358688578443660300131400615316049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082F03AtanP4 * (q11EdgeS000G015082F03AtanDown ^ 2)) = N3.frac (11173703927916114328155279177919476368688740173605133375762490714358688578443660300131400615316049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11173703927916114328155279177919476368688740173605133375762490714358688578443660300131400615316049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (11173703927916114328155279177919476368688740173605133375762490714358688578443660300131400615316049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082F03AtanP4 * (q11EdgeS000G015082F03AtanDown ^ 2)) = q11EdgeS000G015082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082F03AtanDown ^ 2) 4 q11EdgeS000G015082F03AtanP4 q11EdgeS000G015082F03AtanP5 q11EdgeS000G015082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0b07c04e5531b995 : q11EdgeS000G015082F03AtanP6 = N3.frac (286970061961405973778812971717516752811113137766707029779401093401782366677131088303896704584821580077509427502387041) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G015082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082F03AtanP6_exact : (q11EdgeS000G015082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G015082F03AtanP6 := by
  have hBridge1 : q11EdgeS000G015082F03AtanP6 = N3.frac (286970061961405973778812971717516752811113137766707029779401093401782366677131088303896704584821580077509427502387041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0b07c04e5531b995
  have hBridge2 : q11EdgeS000G015082F03AtanP5 = N3.frac (11173703927916114328155279177919476368688740173605133375762490714358688578443660300131400615316049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_da85240e1a65fc54
  have hBridge3 : q11EdgeS000G015082F03AtanDown = N3.frac (5067802903) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5067802903 : Int) * (5067802903 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (25682626263655227409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G015082F03AtanDown * q11EdgeS000G015082F03AtanDown) = N3.frac (25682626263655227409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082F03AtanDown ^ 2) = (q11EdgeS000G015082F03AtanDown * q11EdgeS000G015082F03AtanDown) := pow_two q11EdgeS000G015082F03AtanDown
  have hBridge10 : (q11EdgeS000G015082F03AtanDown ^ 2) = N3.frac (25682626263655227409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11173703927916114328155279177919476368688740173605133375762490714358688578443660300131400615316049 : Int) * (25682626263655227409 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (286970061961405973778812971717516752811113137766707029779401093401782366677131088303896704584821580077509427502387041 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082F03AtanP5 * (q11EdgeS000G015082F03AtanDown ^ 2)) = N3.frac (286970061961405973778812971717516752811113137766707029779401093401782366677131088303896704584821580077509427502387041) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (286970061961405973778812971717516752811113137766707029779401093401782366677131088303896704584821580077509427502387041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (286970061961405973778812971717516752811113137766707029779401093401782366677131088303896704584821580077509427502387041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082F03AtanP5 * (q11EdgeS000G015082F03AtanDown ^ 2)) = q11EdgeS000G015082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082F03AtanDown ^ 2) 5 q11EdgeS000G015082F03AtanP5 q11EdgeS000G015082F03AtanP6 q11EdgeS000G015082F03AtanP5_exact hBridge19
def q11EdgeS000G015082F03AtanSeries : QI := ⟨((712625158395984859847582899980478275344450577201145941954983254756003916120921917912558257111906651135161973717362471470169162085187710713781075217569241544977 : Rat) / (45045 * 2 ^ 520)), ((712625158536604023296566770053140675012142727703984770379018012136676378878979196666001834703674322432575557031871872447883072451362340023280419073850086082287 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G015082F03AtanShifted : QI := ⟨((712625158395984859847582899980478275344450577201145941954983254756003916120921917912558257111906651135161973717362471470169162085187710713781075217569241544977 : Rat) / (45045 * 2 ^ 520)), ((712625158536604023296566770053140675012142727703984770379018012136676378878979196666001834703674322432575557031871872447883072451362340023280419073850086082287 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G015082F03AtanPositive : QI := ⟨((4618682349473673558523879790292219922041325124651162213387649047805671418605514488300155907963750771947715012320392154518034401432946740659956207828304888737100628508196780557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4618682349476355656230141346852242670725180018416409410006755131487122461604276453003734390769615796771229289413297150475410780278786198504408202604647260393302057737187968499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G015082F03AtanValue : QI := ⟨((1722041059161 : Rat) / 1099511627776), ((1722041059163 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_cc19888545827628 : q11EdgeS000G015082F03AtanSeries.lo = N3.frac (712625158395984859847582899980478275344450577201145941954983254756003916120921917912558257111906651135161973717362471470169162085187710713781075217569241544977) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G015082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6f792a3291a04a01 : q11EdgeS000G015082F03AtanSeries.hi = N3.frac (712625158536604023296566770053140675012142727703984770379018012136676378878979196666001834703674322432575557031871872447883072451362340023280419073850086082287) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G015082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082F03AtanSeries_exact : atser q11EdgeS000G015082F03AtanRatio = q11EdgeS000G015082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G015082F03AtanRatio q11EdgeS000G015082F03AtanDown q11EdgeS000G015082F03AtanUp q11EdgeS000G015082F03AtanH0 q11EdgeS000G015082F03AtanP6 q11EdgeS000G015082F03AtanSeries
    q11EdgeS000G015082F03AtanDown_exact q11EdgeS000G015082F03AtanUp_exact q11EdgeS000G015082F03AtanH0_exact q11EdgeS000G015082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082F03AtanDown = N3.frac (5067802903) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G015082F03AtanUp = N3.frac (633475363) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G015082F03AtanH0 = N3.frac (8947432467669709989873824437204047290433517879304047850466293174592914479663416897377287447937947543932616278404982811135573) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e164220fdc17b377
  have hBridge7 : q11EdgeS000G015082F03AtanP6 = N3.frac (286970061961405973778812971717516752811113137766707029779401093401782366677131088303896704584821580077509427502387041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0b07c04e5531b995
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (5067802903 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5067802903 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G015082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (5067802903 : Int) * (8947432467669709989873824437204047290433517879304047850466293174592914479663416897377287447937947543932616278404982811135573 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (45343824234053009931850668086575012061808266037239457316243990453851057843268998615427870414925391927003432812085828099937957575968419 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G015082F03AtanDown * q11EdgeS000G015082F03AtanH0) = N3.frac (45343824234053009931850668086575012061808266037239457316243990453851057843268998615427870414925391927003432812085828099937957575968419) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (5067802903 : Int) * (286970061961405973778812971717516752811113137766707029779401093401782366677131088303896704584821580077509427502387041 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1454307713082103067877810257964088295847292570235556822266556310742926823220575393018037065707092213253849241706465085809380023 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G015082F03AtanDown * q11EdgeS000G015082F03AtanP6) = N3.frac (1454307713082103067877810257964088295847292570235556822266556310742926823220575393018037065707092213253849241706465085809380023) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1454307713082103067877810257964088295847292570235556822266556310742926823220575393018037065707092213253849241706465085809380023 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1454307713082103067877810257964088295847292570235556822266556310742926823220575393018037065707092213253849241706465085809380023 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G015082F03AtanDown * q11EdgeS000G015082F03AtanP6) / (13 : Rat)) = N3.frac (1454307713082103067877810257964088295847292570235556822266556310742926823220575393018037065707092213253849241706465085809380023) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((45343824234053009931850668086575012061808266037239457316243990453851057843268998615427870414925391927003432812085828099937957575968419 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1454307713082103067877810257964088295847292570235556822266556310742926823220575393018037065707092213253849241706465085809380023 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (712625158395984859847582899980478275344450577201145941954983254756003916120921917912558257111906651135161973717362471470169162085187710713781075217569241544977 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G015082F03AtanDown * q11EdgeS000G015082F03AtanH0) - ((q11EdgeS000G015082F03AtanDown * q11EdgeS000G015082F03AtanP6) / (13 : Rat))) = N3.frac (712625158395984859847582899980478275344450577201145941954983254756003916120921917912558257111906651135161973717362471470169162085187710713781075217569241544977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((45343824234053009931850668086575012061808266037239457316243990453851057843268998615427870414925391927003432812085828099937957575968419 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1454307713082103067877810257964088295847292570235556822266556310742926823220575393018037065707092213253849241706465085809380023 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (712625158395984859847582899990556627796109551461539167042674386646225653632654326690865492345355134020080561190977468335519311123036885958806878262228245104367 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G015082F03AtanDown * q11EdgeS000G015082F03AtanH0) + ((q11EdgeS000G015082F03AtanDown * q11EdgeS000G015082F03AtanP6) / (13 : Rat))) = N3.frac (712625158395984859847582899990556627796109551461539167042674386646225653632654326690865492345355134020080561190977468335519311123036885958806878262228245104367) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((633475363 : Int) * 1099511627776 - (5067802903 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G015082F03AtanUp - q11EdgeS000G015082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((712625158395984859847582899990556627796109551461539167042674386646225653632654326690865492345355134020080561190977468335519311123036885958806878262228245104367 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (712625158536604023296566770053140675012142727703984770379018012136676378878979196666001834703674322432575557031871872447883072451362340023280419073850086082287 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G015082F03AtanDown * q11EdgeS000G015082F03AtanH0) + ((q11EdgeS000G015082F03AtanDown * q11EdgeS000G015082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G015082F03AtanUp - q11EdgeS000G015082F03AtanDown)) = N3.frac (712625158536604023296566770053140675012142727703984770379018012136676378878979196666001834703674322432575557031871872447883072451362340023280419073850086082287) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G015082F03AtanSeries.lo = N3.frac (712625158395984859847582899980478275344450577201145941954983254756003916120921917912558257111906651135161973717362471470169162085187710713781075217569241544977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cc19888545827628
  have hBridge52 : q11EdgeS000G015082F03AtanSeries.hi = N3.frac (712625158536604023296566770053140675012142727703984770379018012136676378878979196666001834703674322432575557031871872447883072451362340023280419073850086082287) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6f792a3291a04a01
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (712625158395984859847582899980478275344450577201145941954983254756003916120921917912558257111906651135161973717362471470169162085187710713781075217569241544977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (712625158395984859847582899980478275344450577201145941954983254756003916120921917912558257111906651135161973717362471470169162085187710713781075217569241544977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G015082F03AtanDown * q11EdgeS000G015082F03AtanH0) - ((q11EdgeS000G015082F03AtanDown * q11EdgeS000G015082F03AtanP6) / (13 : Rat))) = q11EdgeS000G015082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (712625158536604023296566770053140675012142727703984770379018012136676378878979196666001834703674322432575557031871872447883072451362340023280419073850086082287 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (712625158536604023296566770053140675012142727703984770379018012136676378878979196666001834703674322432575557031871872447883072451362340023280419073850086082287 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G015082F03AtanDown * q11EdgeS000G015082F03AtanH0) + ((q11EdgeS000G015082F03AtanDown * q11EdgeS000G015082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G015082F03AtanUp - q11EdgeS000G015082F03AtanDown)) = q11EdgeS000G015082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_cd1ec3ce07df5b65 : q11EdgeS000G015082F03AtanShifted.lo = N3.frac (712625158395984859847582899980478275344450577201145941954983254756003916120921917912558257111906651135161973717362471470169162085187710713781075217569241544977) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G015082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2662b00b98d17ee9 : q11EdgeS000G015082F03AtanShifted.hi = N3.frac (712625158536604023296566770053140675012142727703984770379018012136676378878979196666001834703674322432575557031871872447883072451362340023280419073850086082287) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G015082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082F03AtanShifted_exact : atanS q11EdgeS000G015082F03AtanReduced = q11EdgeS000G015082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G015082F03AtanReduced q11EdgeS000G015082F03AtanRatio q11EdgeS000G015082F03AtanIndex q11EdgeS000G015082F03AtanSeries q11EdgeS000G015082F03AtanShifted
    q11EdgeS000G015082F03AtanIndex_exact q11EdgeS000G015082F03AtanRatio_exact q11EdgeS000G015082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082F03AtanSeries.lo = N3.frac (712625158395984859847582899980478275344450577201145941954983254756003916120921917912558257111906651135161973717362471470169162085187710713781075217569241544977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cc19888545827628
  have hBridge5 : q11EdgeS000G015082F03AtanSeries.hi = N3.frac (712625158536604023296566770053140675012142727703984770379018012136676378878979196666001834703674322432575557031871872447883072451362340023280419073850086082287) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6f792a3291a04a01
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (712625158395984859847582899980478275344450577201145941954983254756003916120921917912558257111906651135161973717362471470169162085187710713781075217569241544977 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (712625158395984859847582899980478275344450577201145941954983254756003916120921917912558257111906651135161973717362471470169162085187710713781075217569241544977 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G015082F03AtanSeries.lo) = N3.frac (712625158395984859847582899980478275344450577201145941954983254756003916120921917912558257111906651135161973717362471470169162085187710713781075217569241544977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (712625158536604023296566770053140675012142727703984770379018012136676378878979196666001834703674322432575557031871872447883072451362340023280419073850086082287 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (712625158536604023296566770053140675012142727703984770379018012136676378878979196666001834703674322432575557031871872447883072451362340023280419073850086082287 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G015082F03AtanSeries.hi) = N3.frac (712625158536604023296566770053140675012142727703984770379018012136676378878979196666001834703674322432575557031871872447883072451362340023280419073850086082287) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G015082F03AtanShifted.lo = N3.frac (712625158395984859847582899980478275344450577201145941954983254756003916120921917912558257111906651135161973717362471470169162085187710713781075217569241544977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cd1ec3ce07df5b65
  have hBridge17 : q11EdgeS000G015082F03AtanShifted.hi = N3.frac (712625158536604023296566770053140675012142727703984770379018012136676378878979196666001834703674322432575557031871872447883072451362340023280419073850086082287) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2662b00b98d17ee9
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (712625158395984859847582899980478275344450577201145941954983254756003916120921917912558257111906651135161973717362471470169162085187710713781075217569241544977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (712625158395984859847582899980478275344450577201145941954983254756003916120921917912558257111906651135161973717362471470169162085187710713781075217569241544977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G015082F03AtanSeries.lo) = q11EdgeS000G015082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (712625158536604023296566770053140675012142727703984770379018012136676378878979196666001834703674322432575557031871872447883072451362340023280419073850086082287 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (712625158536604023296566770053140675012142727703984770379018012136676378878979196666001834703674322432575557031871872447883072451362340023280419073850086082287 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G015082F03AtanSeries.hi) = q11EdgeS000G015082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G015082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_1b7691da20b433c6 : q11EdgeS000G015082F03AtanPositive.lo = N3.frac (4618682349473673558523879790292219922041325124651162213387649047805671418605514488300155907963750771947715012320392154518034401432946740659956207828304888737100628508196780557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G015082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_14cfc12204cd4874 : q11EdgeS000G015082F03AtanPositive.hi = N3.frac (4618682349476355656230141346852242670725180018416409410006755131487122461604276453003734390769615796771229289413297150475410780278786198504408202604647260393302057737187968499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G015082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082F03AtanPositive_exact : atanP q11EdgeS000G015082F03AtanMagnitude = q11EdgeS000G015082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G015082F03AtanMagnitude q11EdgeS000G015082F03AtanReduced q11EdgeS000G015082F03AtanShifted q11EdgeS000G015082F03AtanPositive
    q11EdgeS000G015082F03AtanReduced_exact q11EdgeS000G015082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082F03AtanMagnitude = N3.frac (29534367407583624410829) (136128030950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (136128030950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136128030949999999999 rfl
  have hInt7 : (1 : Int) * 136128030950000000000 < (29534367407583624410829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29398239376633624410828 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G015082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G015082F03AtanShifted.lo = N3.frac (712625158395984859847582899980478275344450577201145941954983254756003916120921917912558257111906651135161973717362471470169162085187710713781075217569241544977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cd1ec3ce07df5b65
  have hBridge24 : q11EdgeS000G015082F03AtanShifted.hi = N3.frac (712625158536604023296566770053140675012142727703984770379018012136676378878979196666001834703674322432575557031871872447883072451362340023280419073850086082287) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2662b00b98d17ee9
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (712625158536604023296566770053140675012142727703984770379018012136676378878979196666001834703674322432575557031871872447883072451362340023280419073850086082287 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4618682349473673558523879790292219922041325124651162213387649047805671418605514488300155907963750771947715012320392154518034401432946740659956207828304888737100628508196780557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G015082F03AtanShifted.hi) = N3.frac (4618682349473673558523879790292219922041325124651162213387649047805671418605514488300155907963750771947715012320392154518034401432946740659956207828304888737100628508196780557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (712625158395984859847582899980478275344450577201145941954983254756003916120921917912558257111906651135161973717362471470169162085187710713781075217569241544977 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4618682349476355656230141346852242670725180018416409410006755131487122461604276453003734390769615796771229289413297150475410780278786198504408202604647260393302057737187968499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G015082F03AtanShifted.lo) = N3.frac (4618682349476355656230141346852242670725180018416409410006755131487122461604276453003734390769615796771229289413297150475410780278786198504408202604647260393302057737187968499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G015082F03AtanPositive.lo = N3.frac (4618682349473673558523879790292219922041325124651162213387649047805671418605514488300155907963750771947715012320392154518034401432946740659956207828304888737100628508196780557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1b7691da20b433c6
  have hBridge46 : q11EdgeS000G015082F03AtanPositive.hi = N3.frac (4618682349476355656230141346852242670725180018416409410006755131487122461604276453003734390769615796771229289413297150475410780278786198504408202604647260393302057737187968499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_14cfc12204cd4874
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4618682349473673558523879790292219922041325124651162213387649047805671418605514488300155907963750771947715012320392154518034401432946740659956207828304888737100628508196780557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4618682349473673558523879790292219922041325124651162213387649047805671418605514488300155907963750771947715012320392154518034401432946740659956207828304888737100628508196780557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G015082F03AtanShifted.hi) = q11EdgeS000G015082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4618682349476355656230141346852242670725180018416409410006755131487122461604276453003734390769615796771229289413297150475410780278786198504408202604647260393302057737187968499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4618682349476355656230141346852242670725180018416409410006755131487122461604276453003734390769615796771229289413297150475410780278786198504408202604647260393302057737187968499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G015082F03AtanShifted.lo) = q11EdgeS000G015082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G015082F03AtanValue_exact : atanI q11EdgeS000G015082F03AtanArgument = q11EdgeS000G015082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G015082F03AtanArgument q11EdgeS000G015082F03AtanMagnitude q11EdgeS000G015082F03AtanPositive q11EdgeS000G015082F03AtanValue
    q11EdgeS000G015082F03AtanMagnitude_exact q11EdgeS000G015082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082F03AtanArgument = N3.frac (29534367407583624410829) (136128030950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (136128030950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136128030949999999999 rfl
  have hInt7 : (0 : Int) * 136128030950000000000 ≤ (29534367407583624410829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29534367407583624410829 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G015082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G015082F03AtanPositive.lo = N3.frac (4618682349473673558523879790292219922041325124651162213387649047805671418605514488300155907963750771947715012320392154518034401432946740659956207828304888737100628508196780557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1b7691da20b433c6
  have hBridge10 : q11EdgeS000G015082F03AtanPositive.hi = N3.frac (4618682349476355656230141346852242670725180018416409410006755131487122461604276453003734390769615796771229289413297150475410780278786198504408202604647260393302057737187968499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_14cfc12204cd4874
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1722041059161 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4618682349473673558523879790292219922041325124651162213387649047805671418605514488300155907963750771947715012320392154518034401432946740659956207828304888737100628508196780557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1329067424161605349129545869200568899411667344569441255572980778515106870596317193428704539732005989500176619835119908063217725891724719854715632763932391360112748749737951232 rfl
  have hInt13 : (4618682349473673558523879790292219922041325124651162213387649047805671418605514488300155907963750771947715012320392154518034401432946740659956207828304888737100628508196780557 : Int) * 1099511627776 < ((1722041059161 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1619930174492028861565336728671415176820305474710755813272516415002700066584654113065633486444401065677057193895398959908986100530463430747028037741336447039887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G015082F03AtanPositive.lo) = N3.frac (1722041059161) 1099511627776 := root129_rdn_cert (1722041059161 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1722041059163 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4618682349476355656230141346852242670725180018416409410006755131487122461604276453003734390769615796771229289413297150475410780278786198504408202604647260393302057737187968499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1329067440373891099356766724303640677590193298983298117344190530219036097402780848979447757004428861518824091722202859172408359192281556479422077449062049465878453218101428223 rfl
  have hInt17 : (4618682349476355656230141346852242670725180018416409410006755131487122461604276453003734390769615796771229289413297150475410780278786198504408202604647260393302057737187968499 : Int) * 1099511627776 ≤ (1722041059163 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1619930158279743111338115873568343398641779520296898951501306663298770839778190457514890269171978193658409722008316008799795467229906594122321593056206788934121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G015082F03AtanPositive.hi) = N3.frac (1722041059163) 1099511627776 := root129_rup_cert (1722041059163 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G015082F03AtanValue.lo = N3.frac (1722041059161) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G015082F03AtanValue.hi = N3.frac (1722041059163) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1722041059161 : Int) * 1099511627776 = (1722041059161 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G015082F03AtanPositive.lo) = q11EdgeS000G015082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1722041059163 : Int) * 1099511627776 = (1722041059163 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G015082F03AtanPositive.hi) = q11EdgeS000G015082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G015082F03 : EV := ⟨⟨((2542971076927 : Rat) / 549755813888), ((2542971076929 : Rat) / 549755813888)⟩, ⟨((1952717208787 : Rat) / 1099511627776), ((3905434417575 : Rat) / 2199023255552)⟩, ⟨((1722041059161 : Rat) / 1099511627776), ((1722041059163 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G015082F03AtU_exact : edge q11EdgeS000G015082F03U q11EdgeS000G015082Y = q11EdgeS000G015082F03 := by
  refine q11Edge082_exact q11EdgeS000G015082F03U q11EdgeS000G015082Y q11EdgeS000G015082F03LogArgument q11EdgeS000G015082F03AtanArgument q11EdgeS000G015082F03LogValue q11EdgeS000G015082F03AtanValue q11EdgeS000G015082F03
    q11EdgeS000G015082F03LogArgument_exact q11EdgeS000G015082F03AtanArgument_exact q11EdgeS000G015082F03LogValue_exact q11EdgeS000G015082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082F03U = N3.frac (29534367407583624410829) (5000706731023829605000) := rfl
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
  have hInt18 : (0 : Int) * 5000706731023829605000 ≤ (29534367407583624410829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29534367407583624410829 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G015082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000141346204765921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000141346204765920 rfl
  have hInt22 : (0 : Int) * 1000141346204765921 ≤ (27225606190000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27225606190000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G015082F03LogValue.lo = N3.frac (1952717208787) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G015082F03LogValue.hi = N3.frac (3905434417575) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1952717208787 : Int) * (1099511627776 : Int) = (1952717208787 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082F03LogValue.lo) = N3.frac (1952717208787) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3905434417575 : Int) * (2199023255552 : Int) = (3905434417575 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082F03LogValue.hi) = N3.frac (3905434417575) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G015082F03AtanValue.lo = N3.frac (1722041059161) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G015082F03AtanValue.hi = N3.frac (1722041059163) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1952717208787 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (853205581011 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082F03LogValue.lo) - (1 : Rat)) = N3.frac (853205581011) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5498335197858410688038809108480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (29534367407583624410829 : Int) * (853205581011 : Int) * (5498335197858410688038809108480000 : Int) = (25198887103779728113010559505168119 : Int) * 5000706731023829605000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G015082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082F03LogValue.lo) - (1 : Rat))) = N3.frac (25198887103779728113010559505168119) (5498335197858410688038809108480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000141346204765921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8591148746653766700060639232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (27225606190000000 : Int) * (1722041059161 : Int) * (8591148746653766700060639232 : Int) = (366278216560374045363984375 : Int) * 1000141346204765921 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G015082Y * q11EdgeS000G015082F03AtanValue.lo) = N3.frac (366278216560374045363984375) (8591148746653766700060639232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5498335197858410688038809108480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8591148746653766700060639232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5498335197858410688038809108480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((25198887103779728113010559505168119 : Int) * 8591148746653766700060639232 + (366278216560374045363984375 : Int) * 5498335197858410688038809108480000) * (5498335197858410688038809108480000 : Int) = (25433305162378367502043509505168119 : Int) * 5498335197858410688038809108480000 * 8591148746653766700060639232 := rfl
  have hBridge57 : ((q11EdgeS000G015082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082F03AtanValue.lo)) = N3.frac (25433305162378367502043509505168119) (5498335197858410688038809108480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3905434417575 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1706411162023 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082F03LogValue.hi) - (1 : Rat)) = N3.frac (1706411162023) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (10996670395716821376077618216960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (29534367407583624410829 : Int) * (1706411162023 : Int) * (10996670395716821376077618216960000 : Int) = (50397774207588990593428702634747067 : Int) * 5000706731023829605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G015082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082F03LogValue.hi) - (1 : Rat))) = N3.frac (50397774207588990593428702634747067) (10996670395716821376077618216960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000141346204765921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8591148746653766700060639232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (27225606190000000 : Int) * (1722041059163 : Int) * (8591148746653766700060639232 : Int) = (366278216560799445460703125 : Int) * 1000141346204765921 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G015082Y * q11EdgeS000G015082F03AtanValue.hi) = N3.frac (366278216560799445460703125) (8591148746653766700060639232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10996670395716821376077618216960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8591148746653766700060639232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (845897722747447798159816785920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((50397774207588990593428702634747067 : Int) * 8591148746653766700060639232 + (366278216560799445460703125 : Int) * 10996670395716821376077618216960000) * (845897722747447798159816785920000 : Int) = (3912816178829754914124492510365159 : Int) * 10996670395716821376077618216960000 * 8591148746653766700060639232 := rfl
  have hBridge77 : ((q11EdgeS000G015082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082F03AtanValue.hi)) = N3.frac (3912816178829754914124492510365159) (845897722747447798159816785920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5498335197858410688038809108480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5085942153854 : Int) * 5498335197858410688038809108480000 ≤ (25433305162378367502043509505168119 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3118344928003270079202070148153344 rfl
  have hInt80 : (25433305162378367502043509505168119 : Int) * 1099511627776 < ((5085942153854 : Int)+1) * 5498335197858410688038809108480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2379990269855140608836738960326655 rfl
  have hBridge81 : (rdn ((q11EdgeS000G015082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082F03AtanValue.lo))) = N3.frac (5085942153854) 1099511627776 := root129_rdn_cert (5085942153854 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (845897722747447798159816785920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5085942153858 : Int)-1) * 845897722747447798159816785920000 < (3912816178829754914124492510365159 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 486058189545068691048652953616383 rfl
  have hInt84 : (3912816178829754914124492510365159 : Int) * 1099511627776 ≤ (5085942153858 : Int) * 845897722747447798159816785920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 359839533202379107111163832303616 rfl
  have hBridge85 : (rup ((q11EdgeS000G015082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082F03AtanValue.hi))) = N3.frac (5085942153858) 1099511627776 := root129_rup_cert (5085942153858 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G015082F03.g.lo = N3.frac (2542971076927) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5085942153854 : Int) * 549755813888 = (2542971076927 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G015082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082F03AtanValue.lo))) = q11EdgeS000G015082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G015082F03.g.hi = N3.frac (2542971076929) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5085942153858 : Int) * 549755813888 = (2542971076929 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G015082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082F03AtanValue.hi))) = q11EdgeS000G015082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G015082F03.l.lo = N3.frac (1952717208787) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1952717208787 : Int) * 1099511627776 = (1952717208787 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082F03LogValue.lo) = q11EdgeS000G015082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G015082F03.l.hi = N3.frac (3905434417575) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3905434417575 : Int) * 2199023255552 = (3905434417575 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082F03LogValue.hi) = q11EdgeS000G015082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G015082F03.a.lo = N3.frac (1722041059161) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1722041059161 : Int) * 1099511627776 = (1722041059161 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G015082F03AtanValue.lo = q11EdgeS000G015082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G015082F03.a.hi = N3.frac (1722041059163) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1722041059163 : Int) * 1099511627776 = (1722041059163 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G015082F03AtanValue.hi = q11EdgeS000G015082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G015082F03_exact : edge (q11EdgeS000G015082X + frequencyEdge 3) q11EdgeS000G015082Y = q11EdgeS000G015082F03 := by
  rw [q11EdgeS000G015082F03U_exact]
  exact q11EdgeS000G015082F03AtU_exact

end Li2Lean.P0.Q11Data
end
