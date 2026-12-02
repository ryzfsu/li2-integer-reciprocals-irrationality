/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G012.Coordinates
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
def q11EdgeS003G012082P06U : Rat := ((6959277267468383711721 : Rat) / 5063226162868732645000)
def q11EdgeS003G012082P06LogArgument : Rat := ((50089361689001817841867956794419540832781841 : Rat) / 25636259176358429956649613388488696025000000)
def q11EdgeS003G012082P06AtanArgument : Rat := ((6959277267468383711721 : Rat) / 1287564213350000000000)
theorem q11EdgeS003G012082P06U_exact : q11EdgeS003G012082X - pinnedEdge 6 = q11EdgeS003G012082P06U := by
  have hBridge1 : q11EdgeS003G012082X = N3.frac (12022503430337116356721) (5063226162868732645000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12022503430337116356721 : Int) * 32 - (32 : Int) * 5063226162868732645000) * (5063226162868732645000 : Int) = (6959277267468383711721 : Int) * 5063226162868732645000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G012082X - pinnedEdge 6) = N3.frac (6959277267468383711721) (5063226162868732645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G012082P06U = N3.frac (6959277267468383711721) (5063226162868732645000) := rfl
  have hInt9 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6959277267468383711721 : Int) * 5063226162868732645000 = (6959277267468383711721 : Int) * 5063226162868732645000 := rfl
  have hBridge12 : (q11EdgeS003G012082X - pinnedEdge 6) = q11EdgeS003G012082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G012082P06LogArgument_exact : q11EdgeS003G012082P06U ^ 2 + q11EdgeS003G012082Y ^ 2 = q11EdgeS003G012082P06LogArgument := by
  have hBridge1 : q11EdgeS003G012082P06U = N3.frac (6959277267468383711721) (5063226162868732645000) := rfl
  have hInt2 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6959277267468383711721 : Int) * (6959277267468383711721 : Int) * (25636259176358429956649613388488696025000000 : Int) = (48431540085502213523645456794419540832781841 : Int) * 5063226162868732645000 * 5063226162868732645000 := rfl
  have hBridge6 : (q11EdgeS003G012082P06U * q11EdgeS003G012082P06U) = N3.frac (48431540085502213523645456794419540832781841) (25636259176358429956649613388488696025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P06U ^ 2) = (q11EdgeS003G012082P06U * q11EdgeS003G012082P06U) := pow_two q11EdgeS003G012082P06U
  have hBridge8 : (q11EdgeS003G012082P06U ^ 2) = N3.frac (48431540085502213523645456794419540832781841) (25636259176358429956649613388488696025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082Y = N3.frac (257512842670000000) (1012645232573746529) := rfl
  have hInt10 : (1012645232573746529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1012645232573746529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1025450367054337198265984535539547841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (257512842670000000 : Int) * (257512842670000000 : Int) * (1025450367054337198265984535539547841 : Int) = (66312864139984172728900000000000000 : Int) * 1012645232573746529 * 1012645232573746529 := rfl
  have hBridge14 : (q11EdgeS003G012082Y * q11EdgeS003G012082Y) = N3.frac (66312864139984172728900000000000000) (1025450367054337198265984535539547841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G012082Y ^ 2) = (q11EdgeS003G012082Y * q11EdgeS003G012082Y) := pow_two q11EdgeS003G012082Y
  have hBridge16 : (q11EdgeS003G012082Y ^ 2) = N3.frac (66312864139984172728900000000000000) (1025450367054337198265984535539547841) := hBridge15.trans hBridge14
  have hInt17 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1025450367054337198265984535539547841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((48431540085502213523645456794419540832781841 : Int) * 1025450367054337198265984535539547841 + (66312864139984172728900000000000000 : Int) * 25636259176358429956649613388488696025000000) * (25636259176358429956649613388488696025000000 : Int) = (50089361689001817841867956794419540832781841 : Int) * 25636259176358429956649613388488696025000000 * 1025450367054337198265984535539547841 := rfl
  have hBridge21 : ((q11EdgeS003G012082P06U ^ 2) + (q11EdgeS003G012082Y ^ 2)) = N3.frac (50089361689001817841867956794419540832781841) (25636259176358429956649613388488696025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G012082P06LogArgument = N3.frac (50089361689001817841867956794419540832781841) (25636259176358429956649613388488696025000000) := rfl
  have hInt23 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50089361689001817841867956794419540832781841 : Int) * 25636259176358429956649613388488696025000000 = (50089361689001817841867956794419540832781841 : Int) * 25636259176358429956649613388488696025000000 := rfl
  have hBridge26 : ((q11EdgeS003G012082P06U ^ 2) + (q11EdgeS003G012082Y ^ 2)) = q11EdgeS003G012082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G012082P06AtanArgument_exact : q11EdgeS003G012082P06U / q11EdgeS003G012082Y = q11EdgeS003G012082P06AtanArgument := by
  have hBridge1 : q11EdgeS003G012082P06U = N3.frac (6959277267468383711721) (5063226162868732645000) := rfl
  have hBridge2 : q11EdgeS003G012082Y = N3.frac (257512842670000000) (1012645232573746529) := rfl
  have hInt3 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1012645232573746529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1287564213350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (257512842670000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6959277267468383711721 : Int) * 1012645232573746529 * (1287564213350000000000 : Int) = (6959277267468383711721 : Int) * 5063226162868732645000 * (257512842670000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G012082P06U / q11EdgeS003G012082Y) = N3.frac (6959277267468383711721) (1287564213350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G012082P06AtanArgument = N3.frac (6959277267468383711721) (1287564213350000000000) := rfl
  have hInt10 : (1287564213350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1287564213350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6959277267468383711721 : Int) * 1287564213350000000000 = (6959277267468383711721 : Int) * 1287564213350000000000 := rfl
  have hBridge13 : (q11EdgeS003G012082P06U / q11EdgeS003G012082Y) = q11EdgeS003G012082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G012082P06LogK : Int := 1
def q11EdgeS003G012082P06LogDown : Rat := ((1074139468361 : Rat) / 1099511627776)
def q11EdgeS003G012082P06LogUp : Rat := ((537069734181 : Rat) / 549755813888)
def q11EdgeS003G012082P06LogY : Rat := ((-25372159415 : Rat) / 2173651096137)
theorem q11EdgeS003G012082P06LogK_exact : logRed q11EdgeS003G012082P06LogArgument = q11EdgeS003G012082P06LogK := by
  have hBridge1 : q11EdgeS003G012082P06LogArgument = N3.frac (50089361689001817841867956794419540832781841) (25636259176358429956649613388488696025000000) := rfl
  have hInt2 : (25636259176358429956649613388488696025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2263363833385269283171749358843366018459761 : Int) * 50089361689001817841867956794419540832781841 + (-4422269602765983791089206886581532949930390 : Int) * 25636259176358429956649613388488696025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G012082P06LogArgument.num = (50089361689001817841867956794419540832781841 : Int) ∧ q11EdgeS003G012082P06LogArgument.den = (25636259176358429956649613388488696025000000 : Nat) := N3.canonical hInt2 (2263363833385269283171749358843366018459761) (-4422269602765983791089206886581532949930390) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 50089361689001817841867956794419540832781841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (50089361689001817841867956794419540832781841 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 50089361689001817841867956794419540832781841 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25636259176358429956649613388488696025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25636259176358429956649613388488696025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25636259176358429956649613388488696025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (51272518352716859913299226776977392050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50089361689001817841867956794419540832781841 : Int) * 1 * (51272518352716859913299226776977392050000000 : Int) = (50089361689001817841867956794419540832781841 : Int) * 25636259176358429956649613388488696025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G012082P06LogArgument / pow2z (1 : Int)) = N3.frac (50089361689001817841867956794419540832781841) (51272518352716859913299226776977392050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (51272518352716859913299226776977392050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51272518352716859913299226776977392049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (50089361689001817841867956794419540832781841 : Int) * 3 ≤ (4 : Int) * 51272518352716859913299226776977392050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54821988343861986127593036724650945701654477 rfl
  have hBridge42 : (q11EdgeS003G012082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (51272518352716859913299226776977392050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51272518352716859913299226776977392049999999 rfl
  have hInt45 : (2 : Int) * 51272518352716859913299226776977392050000000 ≤ (50089361689001817841867956794419540832781841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47723048361571733699005416829303838398345523 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G012082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G012082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G012082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 50089361689001817841867956794419540832781841 : Int) - (Nat.log2 25636259176358429956649613388488696025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G012082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G012082P06LogDown_exact : rdn (q11EdgeS003G012082P06LogArgument / pow2z q11EdgeS003G012082P06LogK) = q11EdgeS003G012082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G012082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G012082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G012082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P06LogArgument = N3.frac (50089361689001817841867956794419540832781841) (25636259176358429956649613388488696025000000) := rfl
  have hInt10 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (51272518352716859913299226776977392050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (50089361689001817841867956794419540832781841 : Int) * 1 * (51272518352716859913299226776977392050000000 : Int) = (50089361689001817841867956794419540832781841 : Int) * 25636259176358429956649613388488696025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082P06LogArgument / pow2z q11EdgeS003G012082P06LogK) = N3.frac (50089361689001817841867956794419540832781841) (51272518352716859913299226776977392050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (51272518352716859913299226776977392050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1074139468361 : Int) * 51272518352716859913299226776977392050000000 ≤ (50089361689001817841867956794419540832781841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18298024702732535752596923011192690154015616 rfl
  have hInt18 : (50089361689001817841867956794419540832781841 : Int) * 1099511627776 < ((1074139468361 : Int)+1) * 51272518352716859913299226776977392050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32974493649984324160702303765784701895984383 rfl
  have hBridge19 : (rdn (q11EdgeS003G012082P06LogArgument / pow2z q11EdgeS003G012082P06LogK)) = N3.frac (1074139468361) 1099511627776 := root129_rdn_cert (1074139468361 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G012082P06LogDown = N3.frac (1074139468361) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1074139468361 : Int) * 1099511627776 = (1074139468361 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G012082P06LogArgument / pow2z q11EdgeS003G012082P06LogK)) = q11EdgeS003G012082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G012082P06LogUp_exact : rup (q11EdgeS003G012082P06LogArgument / pow2z q11EdgeS003G012082P06LogK) = q11EdgeS003G012082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G012082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G012082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G012082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P06LogArgument = N3.frac (50089361689001817841867956794419540832781841) (25636259176358429956649613388488696025000000) := rfl
  have hInt10 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (51272518352716859913299226776977392050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (50089361689001817841867956794419540832781841 : Int) * 1 * (51272518352716859913299226776977392050000000 : Int) = (50089361689001817841867956794419540832781841 : Int) * 25636259176358429956649613388488696025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082P06LogArgument / pow2z q11EdgeS003G012082P06LogK) = N3.frac (50089361689001817841867956794419540832781841) (51272518352716859913299226776977392050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (51272518352716859913299226776977392050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1074139468362 : Int)-1) * 51272518352716859913299226776977392050000000 < (50089361689001817841867956794419540832781841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18298024702732535752596923011192690154015615 rfl
  have hInt18 : (50089361689001817841867956794419540832781841 : Int) * 1099511627776 ≤ (1074139468362 : Int) * 51272518352716859913299226776977392050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32974493649984324160702303765784701895984384 rfl
  have hBridge19 : (rup (q11EdgeS003G012082P06LogArgument / pow2z q11EdgeS003G012082P06LogK)) = N3.frac (1074139468362) 1099511627776 := root129_rup_cert (1074139468362 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G012082P06LogUp = N3.frac (537069734181) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1074139468362 : Int) * 549755813888 = (537069734181 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G012082P06LogArgument / pow2z q11EdgeS003G012082P06LogK)) = q11EdgeS003G012082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G012082P06LogY_exact : logCoordinate q11EdgeS003G012082P06LogDown = q11EdgeS003G012082P06LogY := by
  have hBridge1 : q11EdgeS003G012082P06LogDown = N3.frac (1074139468361) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1074139468361 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-25372159415 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G012082P06LogDown - (1 : Rat)) = N3.frac (-25372159415) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1074139468361 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2173651096137 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G012082P06LogDown + (1 : Rat)) = N3.frac (2173651096137) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2173651096137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2173651096137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-25372159415 : Int) * 1099511627776 * (2173651096137 : Int) = (-25372159415 : Int) * 1099511627776 * (2173651096137 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G012082P06LogDown - (1 : Rat)) / (q11EdgeS003G012082P06LogDown + (1 : Rat))) = N3.frac (-25372159415) (2173651096137) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G012082P06LogDown = ((q11EdgeS003G012082P06LogDown - (1 : Rat)) / (q11EdgeS003G012082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G012082P06LogDown = N3.frac (-25372159415) (2173651096137) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G012082P06LogY = N3.frac (-25372159415) (2173651096137) := rfl
  have hInt23 : (2173651096137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2173651096137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-25372159415 : Int) * 2173651096137 = (-25372159415 : Int) * 2173651096137 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G012082P06LogDown = q11EdgeS003G012082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G012082P06LogH0 : Rat := ((6714984761807461051396716727669016232834112771064199462208088885858137784884033687060669849582455728234483218487388597581524 : Rat) / 6714679779426383768374945198777542819925605758774323277654433266644876230607923214317349298309087837020638301300824229244199)
def q11EdgeS003G012082P06LogH1 : Rat := ((473761633948667199497982877320515922246963616773730444968976774747394900308385213377894258819947037 : Rat) / 1421168710348290368593963415854130786887744436425375604698598906726378956535331445398299344081380471)
def q11EdgeS003G012082P06LogH2 : Rat := ((300821059521391861973472197839859864932003198959175664651707584708089655584 : Rat) / 1503958915108206319320693045176236409121456641412571612904811373291030029795)
def q11EdgeS003G012082P06LogH3 : Rat := ((9095661401257410370599552249289741749907168325173 : Rat) / 63662882580045650490746785423354289264247639359511)
def q11EdgeS003G012082P06LogH4 : Rat := ((641705477572516288121364 : Rat) / 5774705551679266419950051)
def q11EdgeS003G012082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G012082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G012082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G012082P06LogP1 : Rat := ((643746473380173142225 : Rat) / 4724759087737581616322769)
def q11EdgeS003G012082P06LogP2 : Rat := ((414409521989409968017873862919230077950625 : Rat) / 22323348437158864457794327356241114417333587827361)
def q11EdgeS003G012082P06LogP3 : Rat := ((266774668315845980405223320928231707985932522007845794652640625 : Rat) / 105472443397198884731581070700671124795530725501660866359558200204825482609)
def q11EdgeS003G012082P06LogP4 : Rat := ((171735251915491263816756938754685776862845446796436201624061364336612113799937890625 : Rat) / 498331885446803116260220938026773133064533763421884952296911304956003010733168169165637432340224321)
def q11EdgeS003G012082P06LogP5 : Rat := ((110553962775653125495864061541358913094162531351778110128141585930425090073855024623225188513744619140625 : Rat) / 2354498104474186516183422342428489040753134486842944525930775301291060496446934114111278325381108722072171871884704599864849)
def q11EdgeS003G012082P06LogP6 : Rat := ((71168723655029637223234597151109645449109841233977547522462284955725259248616038337885491020599477225543904225502285400390625 : Rat) / 11124436316175322616797463590722836754359202847604571861794135964548286425003680869483063424539941720883406702415680353531122512000165926009761446881)
theorem q11EdgeS003G012082P06LogH6_exact : hsum (q11EdgeS003G012082P06LogY ^ 2) 6 0 = q11EdgeS003G012082P06LogH6 := by
  have hBridge1 : q11EdgeS003G012082P06LogY = N3.frac (-25372159415) (2173651096137) := rfl
  have hInt2 : (2173651096137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2173651096137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4724759087737581616322769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25372159415 : Int) * (-25372159415 : Int) * (4724759087737581616322769 : Int) = (643746473380173142225 : Int) * 2173651096137 * 2173651096137 := rfl
  have hBridge6 : (q11EdgeS003G012082P06LogY * q11EdgeS003G012082P06LogY) = N3.frac (643746473380173142225) (4724759087737581616322769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P06LogY ^ 2) = (q11EdgeS003G012082P06LogY * q11EdgeS003G012082P06LogY) := pow_two q11EdgeS003G012082P06LogY
  have hBridge8 : (q11EdgeS003G012082P06LogY ^ 2) = N3.frac (643746473380173142225) (4724759087737581616322769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G012082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G012082P06LogH5_exact : hsum (q11EdgeS003G012082P06LogY ^ 2) 5 1 = q11EdgeS003G012082P06LogH5 := by
  have hBridge1 : q11EdgeS003G012082P06LogY = N3.frac (-25372159415) (2173651096137) := rfl
  have hInt2 : (2173651096137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2173651096137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4724759087737581616322769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25372159415 : Int) * (-25372159415 : Int) * (4724759087737581616322769 : Int) = (643746473380173142225 : Int) * 2173651096137 * 2173651096137 := rfl
  have hBridge6 : (q11EdgeS003G012082P06LogY * q11EdgeS003G012082P06LogY) = N3.frac (643746473380173142225) (4724759087737581616322769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P06LogY ^ 2) = (q11EdgeS003G012082P06LogY * q11EdgeS003G012082P06LogY) := pow_two q11EdgeS003G012082P06LogY
  have hBridge8 : (q11EdgeS003G012082P06LogY ^ 2) = N3.frac (643746473380173142225) (4724759087737581616322769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4724759087737581616322769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (643746473380173142225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4724759087737581616322769 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G012082P06LogY ^ 2) * q11EdgeS003G012082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G012082P06LogY ^ 2) * q11EdgeS003G012082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G012082P06LogY ^ 2) * q11EdgeS003G012082P06LogH6)) = q11EdgeS003G012082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082P06LogY ^ 2) 5 0 q11EdgeS003G012082P06LogH6 q11EdgeS003G012082P06LogH5 q11EdgeS003G012082P06LogH6_exact hBridge32
theorem q11EdgeS003G012082P06LogH4_exact : hsum (q11EdgeS003G012082P06LogY ^ 2) 4 2 = q11EdgeS003G012082P06LogH4 := by
  have hBridge1 : q11EdgeS003G012082P06LogY = N3.frac (-25372159415) (2173651096137) := rfl
  have hInt2 : (2173651096137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2173651096137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4724759087737581616322769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25372159415 : Int) * (-25372159415 : Int) * (4724759087737581616322769 : Int) = (643746473380173142225 : Int) * 2173651096137 * 2173651096137 := rfl
  have hBridge6 : (q11EdgeS003G012082P06LogY * q11EdgeS003G012082P06LogY) = N3.frac (643746473380173142225) (4724759087737581616322769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P06LogY ^ 2) = (q11EdgeS003G012082P06LogY * q11EdgeS003G012082P06LogY) := pow_two q11EdgeS003G012082P06LogY
  have hBridge8 : (q11EdgeS003G012082P06LogY ^ 2) = N3.frac (643746473380173142225) (4724759087737581616322769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P06LogH4 = N3.frac (641705477572516288121364) (5774705551679266419950051) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4724759087737581616322769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51972349965113397779550459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (643746473380173142225 : Int) * (1 : Int) * (51972349965113397779550459 : Int) = (643746473380173142225 : Int) * 4724759087737581616322769 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G012082P06LogY ^ 2) * q11EdgeS003G012082P06LogH5) = N3.frac (643746473380173142225) (51972349965113397779550459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51972349965113397779550459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5774705551679266419950051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 51972349965113397779550459 + (643746473380173142225 : Int) * 9) * (5774705551679266419950051 : Int) = (641705477572516288121364 : Int) * 9 * 51972349965113397779550459 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G012082P06LogY ^ 2) * q11EdgeS003G012082P06LogH5)) = N3.frac (641705477572516288121364) (5774705551679266419950051) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5774705551679266419950051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5774705551679266419950051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (641705477572516288121364 : Int) * 5774705551679266419950051 = (641705477572516288121364 : Int) * 5774705551679266419950051 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G012082P06LogY ^ 2) * q11EdgeS003G012082P06LogH5)) = q11EdgeS003G012082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082P06LogY ^ 2) 4 1 q11EdgeS003G012082P06LogH5 q11EdgeS003G012082P06LogH4 q11EdgeS003G012082P06LogH5_exact hBridge32
theorem q11EdgeS003G012082P06LogH3_exact : hsum (q11EdgeS003G012082P06LogY ^ 2) 3 3 = q11EdgeS003G012082P06LogH3 := by
  have hBridge1 : q11EdgeS003G012082P06LogY = N3.frac (-25372159415) (2173651096137) := rfl
  have hInt2 : (2173651096137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2173651096137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4724759087737581616322769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25372159415 : Int) * (-25372159415 : Int) * (4724759087737581616322769 : Int) = (643746473380173142225 : Int) * 2173651096137 * 2173651096137 := rfl
  have hBridge6 : (q11EdgeS003G012082P06LogY * q11EdgeS003G012082P06LogY) = N3.frac (643746473380173142225) (4724759087737581616322769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P06LogY ^ 2) = (q11EdgeS003G012082P06LogY * q11EdgeS003G012082P06LogY) := pow_two q11EdgeS003G012082P06LogY
  have hBridge8 : (q11EdgeS003G012082P06LogY ^ 2) = N3.frac (643746473380173142225) (4724759087737581616322769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P06LogH3 = N3.frac (9095661401257410370599552249289741749907168325173) (63662882580045650490746785423354289264247639359511) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082P06LogH4 = N3.frac (641705477572516288121364) (5774705551679266419950051) := rfl
  have hInt19 : (4724759087737581616322769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5774705551679266419950051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9094697511435092927249540774764898466321091337073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (643746473380173142225 : Int) * (641705477572516288121364 : Int) * (9094697511435092927249540774764898466321091337073 : Int) = (137698546045349050001639217834754798010998300 : Int) * 4724759087737581616322769 * 5774705551679266419950051 := rfl
  have hBridge23 : ((q11EdgeS003G012082P06LogY ^ 2) * q11EdgeS003G012082P06LogH4) = N3.frac (137698546045349050001639217834754798010998300) (9094697511435092927249540774764898466321091337073) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9094697511435092927249540774764898466321091337073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (63662882580045650490746785423354289264247639359511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9094697511435092927249540774764898466321091337073 + (137698546045349050001639217834754798010998300 : Int) * 7) * (63662882580045650490746785423354289264247639359511 : Int) = (9095661401257410370599552249289741749907168325173 : Int) * 7 * 9094697511435092927249540774764898466321091337073 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G012082P06LogY ^ 2) * q11EdgeS003G012082P06LogH4)) = N3.frac (9095661401257410370599552249289741749907168325173) (63662882580045650490746785423354289264247639359511) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (63662882580045650490746785423354289264247639359511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (63662882580045650490746785423354289264247639359511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9095661401257410370599552249289741749907168325173 : Int) * 63662882580045650490746785423354289264247639359511 = (9095661401257410370599552249289741749907168325173 : Int) * 63662882580045650490746785423354289264247639359511 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G012082P06LogY ^ 2) * q11EdgeS003G012082P06LogH4)) = q11EdgeS003G012082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082P06LogY ^ 2) 3 2 q11EdgeS003G012082P06LogH4 q11EdgeS003G012082P06LogH3 q11EdgeS003G012082P06LogH4_exact hBridge32
theorem q11EdgeS003G012082P06LogH2_exact : hsum (q11EdgeS003G012082P06LogY ^ 2) 2 4 = q11EdgeS003G012082P06LogH2 := by
  have hBridge1 : q11EdgeS003G012082P06LogY = N3.frac (-25372159415) (2173651096137) := rfl
  have hInt2 : (2173651096137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2173651096137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4724759087737581616322769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25372159415 : Int) * (-25372159415 : Int) * (4724759087737581616322769 : Int) = (643746473380173142225 : Int) * 2173651096137 * 2173651096137 := rfl
  have hBridge6 : (q11EdgeS003G012082P06LogY * q11EdgeS003G012082P06LogY) = N3.frac (643746473380173142225) (4724759087737581616322769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P06LogY ^ 2) = (q11EdgeS003G012082P06LogY * q11EdgeS003G012082P06LogY) := pow_two q11EdgeS003G012082P06LogY
  have hBridge8 : (q11EdgeS003G012082P06LogY ^ 2) = N3.frac (643746473380173142225) (4724759087737581616322769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P06LogH2 = N3.frac (300821059521391861973472197839859864932003198959175664651707584708089655584) (1503958915108206319320693045176236409121456641412571612904811373291030029795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082P06LogH3 = N3.frac (9095661401257410370599552249289741749907168325173) (63662882580045650490746785423354289264247639359511) := rfl
  have hInt19 : (4724759087737581616322769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (63662882580045650490746785423354289264247639359511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (300791783021641263864138609035247281824291328282514322580962274658206005959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (643746473380173142225 : Int) * (9095661401257410370599552249289741749907168325173 : Int) * (300791783021641263864138609035247281824291328282514322580962274658206005959 : Int) = (5855299950119621866717760922516621542374135332268414149062009976729925 : Int) * 4724759087737581616322769 * 63662882580045650490746785423354289264247639359511 := rfl
  have hBridge23 : ((q11EdgeS003G012082P06LogY ^ 2) * q11EdgeS003G012082P06LogH3) = N3.frac (5855299950119621866717760922516621542374135332268414149062009976729925) (300791783021641263864138609035247281824291328282514322580962274658206005959) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (300791783021641263864138609035247281824291328282514322580962274658206005959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1503958915108206319320693045176236409121456641412571612904811373291030029795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 300791783021641263864138609035247281824291328282514322580962274658206005959 + (5855299950119621866717760922516621542374135332268414149062009976729925 : Int) * 5) * (1503958915108206319320693045176236409121456641412571612904811373291030029795 : Int) = (300821059521391861973472197839859864932003198959175664651707584708089655584 : Int) * 5 * 300791783021641263864138609035247281824291328282514322580962274658206005959 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G012082P06LogY ^ 2) * q11EdgeS003G012082P06LogH3)) = N3.frac (300821059521391861973472197839859864932003198959175664651707584708089655584) (1503958915108206319320693045176236409121456641412571612904811373291030029795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1503958915108206319320693045176236409121456641412571612904811373291030029795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1503958915108206319320693045176236409121456641412571612904811373291030029795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (300821059521391861973472197839859864932003198959175664651707584708089655584 : Int) * 1503958915108206319320693045176236409121456641412571612904811373291030029795 = (300821059521391861973472197839859864932003198959175664651707584708089655584 : Int) * 1503958915108206319320693045176236409121456641412571612904811373291030029795 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G012082P06LogY ^ 2) * q11EdgeS003G012082P06LogH3)) = q11EdgeS003G012082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082P06LogY ^ 2) 2 3 q11EdgeS003G012082P06LogH3 q11EdgeS003G012082P06LogH2 q11EdgeS003G012082P06LogH3_exact hBridge32
theorem q11EdgeS003G012082P06LogH1_exact : hsum (q11EdgeS003G012082P06LogY ^ 2) 1 5 = q11EdgeS003G012082P06LogH1 := by
  have hBridge1 : q11EdgeS003G012082P06LogY = N3.frac (-25372159415) (2173651096137) := rfl
  have hInt2 : (2173651096137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2173651096137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4724759087737581616322769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25372159415 : Int) * (-25372159415 : Int) * (4724759087737581616322769 : Int) = (643746473380173142225 : Int) * 2173651096137 * 2173651096137 := rfl
  have hBridge6 : (q11EdgeS003G012082P06LogY * q11EdgeS003G012082P06LogY) = N3.frac (643746473380173142225) (4724759087737581616322769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P06LogY ^ 2) = (q11EdgeS003G012082P06LogY * q11EdgeS003G012082P06LogY) := pow_two q11EdgeS003G012082P06LogY
  have hBridge8 : (q11EdgeS003G012082P06LogY ^ 2) = N3.frac (643746473380173142225) (4724759087737581616322769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P06LogH1 = N3.frac (473761633948667199497982877320515922246963616773730444968976774747394900308385213377894258819947037) (1421168710348290368593963415854130786887744436425375604698598906726378956535331445398299344081380471) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082P06LogH2 = N3.frac (300821059521391861973472197839859864932003198959175664651707584708089655584) (1503958915108206319320693045176236409121456641412571612904811373291030029795) := rfl
  have hInt19 : (4724759087737581616322769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1503958915108206319320693045176236409121456641412571612904811373291030029795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1421168710348290368593963415854130786887744436425375604698598906726378956535331445398299344081380471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (643746473380173142225 : Int) * (300821059521391861973472197839859864932003198959175664651707584708089655584 : Int) * (1421168710348290368593963415854130786887744436425375604698598906726378956535331445398299344081380471 : Int) = (38730499237076633328405369138993284382137965271910069443805838601914796608064911794477459486880 : Int) * 4724759087737581616322769 * 1503958915108206319320693045176236409121456641412571612904811373291030029795 := rfl
  have hBridge23 : ((q11EdgeS003G012082P06LogY ^ 2) * q11EdgeS003G012082P06LogH2) = N3.frac (38730499237076633328405369138993284382137965271910069443805838601914796608064911794477459486880) (1421168710348290368593963415854130786887744436425375604698598906726378956535331445398299344081380471) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1421168710348290368593963415854130786887744436425375604698598906726378956535331445398299344081380471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1421168710348290368593963415854130786887744436425375604698598906726378956535331445398299344081380471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1421168710348290368593963415854130786887744436425375604698598906726378956535331445398299344081380471 + (38730499237076633328405369138993284382137965271910069443805838601914796608064911794477459486880 : Int) * 3) * (1421168710348290368593963415854130786887744436425375604698598906726378956535331445398299344081380471 : Int) = (473761633948667199497982877320515922246963616773730444968976774747394900308385213377894258819947037 : Int) * 3 * 1421168710348290368593963415854130786887744436425375604698598906726378956535331445398299344081380471 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G012082P06LogY ^ 2) * q11EdgeS003G012082P06LogH2)) = N3.frac (473761633948667199497982877320515922246963616773730444968976774747394900308385213377894258819947037) (1421168710348290368593963415854130786887744436425375604698598906726378956535331445398299344081380471) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1421168710348290368593963415854130786887744436425375604698598906726378956535331445398299344081380471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1421168710348290368593963415854130786887744436425375604698598906726378956535331445398299344081380471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (473761633948667199497982877320515922246963616773730444968976774747394900308385213377894258819947037 : Int) * 1421168710348290368593963415854130786887744436425375604698598906726378956535331445398299344081380471 = (473761633948667199497982877320515922246963616773730444968976774747394900308385213377894258819947037 : Int) * 1421168710348290368593963415854130786887744436425375604698598906726378956535331445398299344081380471 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G012082P06LogY ^ 2) * q11EdgeS003G012082P06LogH2)) = q11EdgeS003G012082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082P06LogY ^ 2) 1 4 q11EdgeS003G012082P06LogH2 q11EdgeS003G012082P06LogH1 q11EdgeS003G012082P06LogH2_exact hBridge32
theorem q11EdgeS003G012082P06LogH0_exact : hsum (q11EdgeS003G012082P06LogY ^ 2) 0 6 = q11EdgeS003G012082P06LogH0 := by
  have hBridge1 : q11EdgeS003G012082P06LogY = N3.frac (-25372159415) (2173651096137) := rfl
  have hInt2 : (2173651096137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2173651096137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4724759087737581616322769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25372159415 : Int) * (-25372159415 : Int) * (4724759087737581616322769 : Int) = (643746473380173142225 : Int) * 2173651096137 * 2173651096137 := rfl
  have hBridge6 : (q11EdgeS003G012082P06LogY * q11EdgeS003G012082P06LogY) = N3.frac (643746473380173142225) (4724759087737581616322769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P06LogY ^ 2) = (q11EdgeS003G012082P06LogY * q11EdgeS003G012082P06LogY) := pow_two q11EdgeS003G012082P06LogY
  have hBridge8 : (q11EdgeS003G012082P06LogY ^ 2) = N3.frac (643746473380173142225) (4724759087737581616322769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P06LogH0 = N3.frac (6714984761807461051396716727669016232834112771064199462208088885858137784884033687060669849582455728234483218487388597581524) (6714679779426383768374945198777542819925605758774323277654433266644876230607923214317349298309087837020638301300824229244199) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082P06LogH1 = N3.frac (473761633948667199497982877320515922246963616773730444968976774747394900308385213377894258819947037) (1421168710348290368593963415854130786887744436425375604698598906726378956535331445398299344081380471) := rfl
  have hInt19 : (4724759087737581616322769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1421168710348290368593963415854130786887744436425375604698598906726378956535331445398299344081380471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6714679779426383768374945198777542819925605758774323277654433266644876230607923214317349298309087837020638301300824229244199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (643746473380173142225 : Int) * (473761633948667199497982877320515922246963616773730444968976774747394900308385213377894258819947037 : Int) * (6714679779426383768374945198777542819925605758774323277654433266644876230607923214317349298309087837020638301300824229244199 : Int) = (304982381077283021771528891473412908507012289876184553655619213261554276110472743320551273367891213844917186564368337325 : Int) * 4724759087737581616322769 * 1421168710348290368593963415854130786887744436425375604698598906726378956535331445398299344081380471 := rfl
  have hBridge23 : ((q11EdgeS003G012082P06LogY ^ 2) * q11EdgeS003G012082P06LogH1) = N3.frac (304982381077283021771528891473412908507012289876184553655619213261554276110472743320551273367891213844917186564368337325) (6714679779426383768374945198777542819925605758774323277654433266644876230607923214317349298309087837020638301300824229244199) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6714679779426383768374945198777542819925605758774323277654433266644876230607923214317349298309087837020638301300824229244199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6714679779426383768374945198777542819925605758774323277654433266644876230607923214317349298309087837020638301300824229244199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6714679779426383768374945198777542819925605758774323277654433266644876230607923214317349298309087837020638301300824229244199 + (304982381077283021771528891473412908507012289876184553655619213261554276110472743320551273367891213844917186564368337325 : Int) * 1) * (6714679779426383768374945198777542819925605758774323277654433266644876230607923214317349298309087837020638301300824229244199 : Int) = (6714984761807461051396716727669016232834112771064199462208088885858137784884033687060669849582455728234483218487388597581524 : Int) * 1 * 6714679779426383768374945198777542819925605758774323277654433266644876230607923214317349298309087837020638301300824229244199 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G012082P06LogY ^ 2) * q11EdgeS003G012082P06LogH1)) = N3.frac (6714984761807461051396716727669016232834112771064199462208088885858137784884033687060669849582455728234483218487388597581524) (6714679779426383768374945198777542819925605758774323277654433266644876230607923214317349298309087837020638301300824229244199) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6714679779426383768374945198777542819925605758774323277654433266644876230607923214317349298309087837020638301300824229244199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6714679779426383768374945198777542819925605758774323277654433266644876230607923214317349298309087837020638301300824229244199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6714984761807461051396716727669016232834112771064199462208088885858137784884033687060669849582455728234483218487388597581524 : Int) * 6714679779426383768374945198777542819925605758774323277654433266644876230607923214317349298309087837020638301300824229244199 = (6714984761807461051396716727669016232834112771064199462208088885858137784884033687060669849582455728234483218487388597581524 : Int) * 6714679779426383768374945198777542819925605758774323277654433266644876230607923214317349298309087837020638301300824229244199 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G012082P06LogY ^ 2) * q11EdgeS003G012082P06LogH1)) = q11EdgeS003G012082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082P06LogY ^ 2) 0 5 q11EdgeS003G012082P06LogH1 q11EdgeS003G012082P06LogH0 q11EdgeS003G012082P06LogH1_exact hBridge32
theorem q11EdgeS003G012082P06LogP0_exact : (q11EdgeS003G012082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G012082P06LogP0 := by
  have hBridge1 : q11EdgeS003G012082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G012082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G012082P06LogP1_exact : (q11EdgeS003G012082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G012082P06LogP1 := by
  have hBridge1 : q11EdgeS003G012082P06LogP1 = N3.frac (643746473380173142225) (4724759087737581616322769) := rfl
  have hBridge2 : q11EdgeS003G012082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G012082P06LogY = N3.frac (-25372159415) (2173651096137) := rfl
  have hInt4 : (2173651096137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2173651096137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4724759087737581616322769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25372159415 : Int) * (-25372159415 : Int) * (4724759087737581616322769 : Int) = (643746473380173142225 : Int) * 2173651096137 * 2173651096137 := rfl
  have hBridge8 : (q11EdgeS003G012082P06LogY * q11EdgeS003G012082P06LogY) = N3.frac (643746473380173142225) (4724759087737581616322769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P06LogY ^ 2) = (q11EdgeS003G012082P06LogY * q11EdgeS003G012082P06LogY) := pow_two q11EdgeS003G012082P06LogY
  have hBridge10 : (q11EdgeS003G012082P06LogY ^ 2) = N3.frac (643746473380173142225) (4724759087737581616322769) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4724759087737581616322769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4724759087737581616322769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (643746473380173142225 : Int) * (4724759087737581616322769 : Int) = (643746473380173142225 : Int) * 1 * 4724759087737581616322769 := rfl
  have hBridge15 : (q11EdgeS003G012082P06LogP0 * (q11EdgeS003G012082P06LogY ^ 2)) = N3.frac (643746473380173142225) (4724759087737581616322769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4724759087737581616322769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4724759087737581616322769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (643746473380173142225 : Int) * 4724759087737581616322769 = (643746473380173142225 : Int) * 4724759087737581616322769 := rfl
  have hBridge19 : (q11EdgeS003G012082P06LogP0 * (q11EdgeS003G012082P06LogY ^ 2)) = q11EdgeS003G012082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P06LogY ^ 2) 0 q11EdgeS003G012082P06LogP0 q11EdgeS003G012082P06LogP1 q11EdgeS003G012082P06LogP0_exact hBridge19
theorem q11EdgeS003G012082P06LogP2_exact : (q11EdgeS003G012082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G012082P06LogP2 := by
  have hBridge1 : q11EdgeS003G012082P06LogP2 = N3.frac (414409521989409968017873862919230077950625) (22323348437158864457794327356241114417333587827361) := rfl
  have hBridge2 : q11EdgeS003G012082P06LogP1 = N3.frac (643746473380173142225) (4724759087737581616322769) := rfl
  have hBridge3 : q11EdgeS003G012082P06LogY = N3.frac (-25372159415) (2173651096137) := rfl
  have hInt4 : (2173651096137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2173651096137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4724759087737581616322769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25372159415 : Int) * (-25372159415 : Int) * (4724759087737581616322769 : Int) = (643746473380173142225 : Int) * 2173651096137 * 2173651096137 := rfl
  have hBridge8 : (q11EdgeS003G012082P06LogY * q11EdgeS003G012082P06LogY) = N3.frac (643746473380173142225) (4724759087737581616322769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P06LogY ^ 2) = (q11EdgeS003G012082P06LogY * q11EdgeS003G012082P06LogY) := pow_two q11EdgeS003G012082P06LogY
  have hBridge10 : (q11EdgeS003G012082P06LogY ^ 2) = N3.frac (643746473380173142225) (4724759087737581616322769) := hBridge9.trans hBridge8
  have hInt11 : (4724759087737581616322769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4724759087737581616322769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22323348437158864457794327356241114417333587827361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (643746473380173142225 : Int) * (643746473380173142225 : Int) * (22323348437158864457794327356241114417333587827361 : Int) = (414409521989409968017873862919230077950625 : Int) * 4724759087737581616322769 * 4724759087737581616322769 := rfl
  have hBridge15 : (q11EdgeS003G012082P06LogP1 * (q11EdgeS003G012082P06LogY ^ 2)) = N3.frac (414409521989409968017873862919230077950625) (22323348437158864457794327356241114417333587827361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22323348437158864457794327356241114417333587827361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22323348437158864457794327356241114417333587827361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (414409521989409968017873862919230077950625 : Int) * 22323348437158864457794327356241114417333587827361 = (414409521989409968017873862919230077950625 : Int) * 22323348437158864457794327356241114417333587827361 := rfl
  have hBridge19 : (q11EdgeS003G012082P06LogP1 * (q11EdgeS003G012082P06LogY ^ 2)) = q11EdgeS003G012082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P06LogY ^ 2) 1 q11EdgeS003G012082P06LogP1 q11EdgeS003G012082P06LogP2 q11EdgeS003G012082P06LogP1_exact hBridge19
theorem q11EdgeS003G012082P06LogP3_exact : (q11EdgeS003G012082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G012082P06LogP3 := by
  have hBridge1 : q11EdgeS003G012082P06LogP3 = N3.frac (266774668315845980405223320928231707985932522007845794652640625) (105472443397198884731581070700671124795530725501660866359558200204825482609) := rfl
  have hBridge2 : q11EdgeS003G012082P06LogP2 = N3.frac (414409521989409968017873862919230077950625) (22323348437158864457794327356241114417333587827361) := rfl
  have hBridge3 : q11EdgeS003G012082P06LogY = N3.frac (-25372159415) (2173651096137) := rfl
  have hInt4 : (2173651096137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2173651096137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4724759087737581616322769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25372159415 : Int) * (-25372159415 : Int) * (4724759087737581616322769 : Int) = (643746473380173142225 : Int) * 2173651096137 * 2173651096137 := rfl
  have hBridge8 : (q11EdgeS003G012082P06LogY * q11EdgeS003G012082P06LogY) = N3.frac (643746473380173142225) (4724759087737581616322769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P06LogY ^ 2) = (q11EdgeS003G012082P06LogY * q11EdgeS003G012082P06LogY) := pow_two q11EdgeS003G012082P06LogY
  have hBridge10 : (q11EdgeS003G012082P06LogY ^ 2) = N3.frac (643746473380173142225) (4724759087737581616322769) := hBridge9.trans hBridge8
  have hInt11 : (22323348437158864457794327356241114417333587827361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4724759087737581616322769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (105472443397198884731581070700671124795530725501660866359558200204825482609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (414409521989409968017873862919230077950625 : Int) * (643746473380173142225 : Int) * (105472443397198884731581070700671124795530725501660866359558200204825482609 : Int) = (266774668315845980405223320928231707985932522007845794652640625 : Int) * 22323348437158864457794327356241114417333587827361 * 4724759087737581616322769 := rfl
  have hBridge15 : (q11EdgeS003G012082P06LogP2 * (q11EdgeS003G012082P06LogY ^ 2)) = N3.frac (266774668315845980405223320928231707985932522007845794652640625) (105472443397198884731581070700671124795530725501660866359558200204825482609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (105472443397198884731581070700671124795530725501660866359558200204825482609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (105472443397198884731581070700671124795530725501660866359558200204825482609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (266774668315845980405223320928231707985932522007845794652640625 : Int) * 105472443397198884731581070700671124795530725501660866359558200204825482609 = (266774668315845980405223320928231707985932522007845794652640625 : Int) * 105472443397198884731581070700671124795530725501660866359558200204825482609 := rfl
  have hBridge19 : (q11EdgeS003G012082P06LogP2 * (q11EdgeS003G012082P06LogY ^ 2)) = q11EdgeS003G012082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P06LogY ^ 2) 2 q11EdgeS003G012082P06LogP2 q11EdgeS003G012082P06LogP3 q11EdgeS003G012082P06LogP2_exact hBridge19
theorem q11EdgeS003G012082P06LogP4_exact : (q11EdgeS003G012082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G012082P06LogP4 := by
  have hBridge1 : q11EdgeS003G012082P06LogP4 = N3.frac (171735251915491263816756938754685776862845446796436201624061364336612113799937890625) (498331885446803116260220938026773133064533763421884952296911304956003010733168169165637432340224321) := rfl
  have hBridge2 : q11EdgeS003G012082P06LogP3 = N3.frac (266774668315845980405223320928231707985932522007845794652640625) (105472443397198884731581070700671124795530725501660866359558200204825482609) := rfl
  have hBridge3 : q11EdgeS003G012082P06LogY = N3.frac (-25372159415) (2173651096137) := rfl
  have hInt4 : (2173651096137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2173651096137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4724759087737581616322769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25372159415 : Int) * (-25372159415 : Int) * (4724759087737581616322769 : Int) = (643746473380173142225 : Int) * 2173651096137 * 2173651096137 := rfl
  have hBridge8 : (q11EdgeS003G012082P06LogY * q11EdgeS003G012082P06LogY) = N3.frac (643746473380173142225) (4724759087737581616322769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P06LogY ^ 2) = (q11EdgeS003G012082P06LogY * q11EdgeS003G012082P06LogY) := pow_two q11EdgeS003G012082P06LogY
  have hBridge10 : (q11EdgeS003G012082P06LogY ^ 2) = N3.frac (643746473380173142225) (4724759087737581616322769) := hBridge9.trans hBridge8
  have hInt11 : (105472443397198884731581070700671124795530725501660866359558200204825482609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4724759087737581616322769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (498331885446803116260220938026773133064533763421884952296911304956003010733168169165637432340224321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (266774668315845980405223320928231707985932522007845794652640625 : Int) * (643746473380173142225 : Int) * (498331885446803116260220938026773133064533763421884952296911304956003010733168169165637432340224321 : Int) = (171735251915491263816756938754685776862845446796436201624061364336612113799937890625 : Int) * 105472443397198884731581070700671124795530725501660866359558200204825482609 * 4724759087737581616322769 := rfl
  have hBridge15 : (q11EdgeS003G012082P06LogP3 * (q11EdgeS003G012082P06LogY ^ 2)) = N3.frac (171735251915491263816756938754685776862845446796436201624061364336612113799937890625) (498331885446803116260220938026773133064533763421884952296911304956003010733168169165637432340224321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (498331885446803116260220938026773133064533763421884952296911304956003010733168169165637432340224321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (498331885446803116260220938026773133064533763421884952296911304956003010733168169165637432340224321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (171735251915491263816756938754685776862845446796436201624061364336612113799937890625 : Int) * 498331885446803116260220938026773133064533763421884952296911304956003010733168169165637432340224321 = (171735251915491263816756938754685776862845446796436201624061364336612113799937890625 : Int) * 498331885446803116260220938026773133064533763421884952296911304956003010733168169165637432340224321 := rfl
  have hBridge19 : (q11EdgeS003G012082P06LogP3 * (q11EdgeS003G012082P06LogY ^ 2)) = q11EdgeS003G012082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P06LogY ^ 2) 3 q11EdgeS003G012082P06LogP3 q11EdgeS003G012082P06LogP4 q11EdgeS003G012082P06LogP3_exact hBridge19
theorem q11EdgeS003G012082P06LogP5_exact : (q11EdgeS003G012082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G012082P06LogP5 := by
  have hBridge1 : q11EdgeS003G012082P06LogP5 = N3.frac (110553962775653125495864061541358913094162531351778110128141585930425090073855024623225188513744619140625) (2354498104474186516183422342428489040753134486842944525930775301291060496446934114111278325381108722072171871884704599864849) := rfl
  have hBridge2 : q11EdgeS003G012082P06LogP4 = N3.frac (171735251915491263816756938754685776862845446796436201624061364336612113799937890625) (498331885446803116260220938026773133064533763421884952296911304956003010733168169165637432340224321) := rfl
  have hBridge3 : q11EdgeS003G012082P06LogY = N3.frac (-25372159415) (2173651096137) := rfl
  have hInt4 : (2173651096137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2173651096137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4724759087737581616322769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25372159415 : Int) * (-25372159415 : Int) * (4724759087737581616322769 : Int) = (643746473380173142225 : Int) * 2173651096137 * 2173651096137 := rfl
  have hBridge8 : (q11EdgeS003G012082P06LogY * q11EdgeS003G012082P06LogY) = N3.frac (643746473380173142225) (4724759087737581616322769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P06LogY ^ 2) = (q11EdgeS003G012082P06LogY * q11EdgeS003G012082P06LogY) := pow_two q11EdgeS003G012082P06LogY
  have hBridge10 : (q11EdgeS003G012082P06LogY ^ 2) = N3.frac (643746473380173142225) (4724759087737581616322769) := hBridge9.trans hBridge8
  have hInt11 : (498331885446803116260220938026773133064533763421884952296911304956003010733168169165637432340224321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4724759087737581616322769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2354498104474186516183422342428489040753134486842944525930775301291060496446934114111278325381108722072171871884704599864849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (171735251915491263816756938754685776862845446796436201624061364336612113799937890625 : Int) * (643746473380173142225 : Int) * (2354498104474186516183422342428489040753134486842944525930775301291060496446934114111278325381108722072171871884704599864849 : Int) = (110553962775653125495864061541358913094162531351778110128141585930425090073855024623225188513744619140625 : Int) * 498331885446803116260220938026773133064533763421884952296911304956003010733168169165637432340224321 * 4724759087737581616322769 := rfl
  have hBridge15 : (q11EdgeS003G012082P06LogP4 * (q11EdgeS003G012082P06LogY ^ 2)) = N3.frac (110553962775653125495864061541358913094162531351778110128141585930425090073855024623225188513744619140625) (2354498104474186516183422342428489040753134486842944525930775301291060496446934114111278325381108722072171871884704599864849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2354498104474186516183422342428489040753134486842944525930775301291060496446934114111278325381108722072171871884704599864849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2354498104474186516183422342428489040753134486842944525930775301291060496446934114111278325381108722072171871884704599864849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (110553962775653125495864061541358913094162531351778110128141585930425090073855024623225188513744619140625 : Int) * 2354498104474186516183422342428489040753134486842944525930775301291060496446934114111278325381108722072171871884704599864849 = (110553962775653125495864061541358913094162531351778110128141585930425090073855024623225188513744619140625 : Int) * 2354498104474186516183422342428489040753134486842944525930775301291060496446934114111278325381108722072171871884704599864849 := rfl
  have hBridge19 : (q11EdgeS003G012082P06LogP4 * (q11EdgeS003G012082P06LogY ^ 2)) = q11EdgeS003G012082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P06LogY ^ 2) 4 q11EdgeS003G012082P06LogP4 q11EdgeS003G012082P06LogP5 q11EdgeS003G012082P06LogP4_exact hBridge19
theorem q11EdgeS003G012082P06LogP6_exact : (q11EdgeS003G012082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G012082P06LogP6 := by
  have hBridge1 : q11EdgeS003G012082P06LogP6 = N3.frac (71168723655029637223234597151109645449109841233977547522462284955725259248616038337885491020599477225543904225502285400390625) (11124436316175322616797463590722836754359202847604571861794135964548286425003680869483063424539941720883406702415680353531122512000165926009761446881) := rfl
  have hBridge2 : q11EdgeS003G012082P06LogP5 = N3.frac (110553962775653125495864061541358913094162531351778110128141585930425090073855024623225188513744619140625) (2354498104474186516183422342428489040753134486842944525930775301291060496446934114111278325381108722072171871884704599864849) := rfl
  have hBridge3 : q11EdgeS003G012082P06LogY = N3.frac (-25372159415) (2173651096137) := rfl
  have hInt4 : (2173651096137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2173651096137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4724759087737581616322769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25372159415 : Int) * (-25372159415 : Int) * (4724759087737581616322769 : Int) = (643746473380173142225 : Int) * 2173651096137 * 2173651096137 := rfl
  have hBridge8 : (q11EdgeS003G012082P06LogY * q11EdgeS003G012082P06LogY) = N3.frac (643746473380173142225) (4724759087737581616322769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P06LogY ^ 2) = (q11EdgeS003G012082P06LogY * q11EdgeS003G012082P06LogY) := pow_two q11EdgeS003G012082P06LogY
  have hBridge10 : (q11EdgeS003G012082P06LogY ^ 2) = N3.frac (643746473380173142225) (4724759087737581616322769) := hBridge9.trans hBridge8
  have hInt11 : (2354498104474186516183422342428489040753134486842944525930775301291060496446934114111278325381108722072171871884704599864849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4724759087737581616322769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11124436316175322616797463590722836754359202847604571861794135964548286425003680869483063424539941720883406702415680353531122512000165926009761446881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (110553962775653125495864061541358913094162531351778110128141585930425090073855024623225188513744619140625 : Int) * (643746473380173142225 : Int) * (11124436316175322616797463590722836754359202847604571861794135964548286425003680869483063424539941720883406702415680353531122512000165926009761446881 : Int) = (71168723655029637223234597151109645449109841233977547522462284955725259248616038337885491020599477225543904225502285400390625 : Int) * 2354498104474186516183422342428489040753134486842944525930775301291060496446934114111278325381108722072171871884704599864849 * 4724759087737581616322769 := rfl
  have hBridge15 : (q11EdgeS003G012082P06LogP5 * (q11EdgeS003G012082P06LogY ^ 2)) = N3.frac (71168723655029637223234597151109645449109841233977547522462284955725259248616038337885491020599477225543904225502285400390625) (11124436316175322616797463590722836754359202847604571861794135964548286425003680869483063424539941720883406702415680353531122512000165926009761446881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11124436316175322616797463590722836754359202847604571861794135964548286425003680869483063424539941720883406702415680353531122512000165926009761446881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11124436316175322616797463590722836754359202847604571861794135964548286425003680869483063424539941720883406702415680353531122512000165926009761446881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (71168723655029637223234597151109645449109841233977547522462284955725259248616038337885491020599477225543904225502285400390625 : Int) * 11124436316175322616797463590722836754359202847604571861794135964548286425003680869483063424539941720883406702415680353531122512000165926009761446881 = (71168723655029637223234597151109645449109841233977547522462284955725259248616038337885491020599477225543904225502285400390625 : Int) * 11124436316175322616797463590722836754359202847604571861794135964548286425003680869483063424539941720883406702415680353531122512000165926009761446881 := rfl
  have hBridge19 : (q11EdgeS003G012082P06LogP5 * (q11EdgeS003G012082P06LogY ^ 2)) = q11EdgeS003G012082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P06LogY ^ 2) 5 q11EdgeS003G012082P06LogP5 q11EdgeS003G012082P06LogP6 q11EdgeS003G012082P06LogP5_exact hBridge19
def q11EdgeS003G012082P06LogPositive : QI := ⟨((736453900445 : Rat) / 1099511627776), ((736453900447 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G012082P06LogPositive_exact : logPos q11EdgeS003G012082P06LogArgument q11EdgeS003G012082P06LogK = q11EdgeS003G012082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G012082P06LogArgument q11EdgeS003G012082P06LogK q11EdgeS003G012082P06LogDown q11EdgeS003G012082P06LogUp q11EdgeS003G012082P06LogY q11EdgeS003G012082P06LogH0 q11EdgeS003G012082P06LogP6 q11EdgeS003G012082P06LogPositive
    q11EdgeS003G012082P06LogDown_exact q11EdgeS003G012082P06LogUp_exact q11EdgeS003G012082P06LogY_exact q11EdgeS003G012082P06LogH0_exact q11EdgeS003G012082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082P06LogDown = N3.frac (1074139468361) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G012082P06LogUp = N3.frac (537069734181) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G012082P06LogY = N3.frac (-25372159415) (2173651096137) := rfl
  have hBridge7 : q11EdgeS003G012082P06LogH0 = N3.frac (6714984761807461051396716727669016232834112771064199462208088885858137784884033687060669849582455728234483218487388597581524) (6714679779426383768374945198777542819925605758774323277654433266644876230607923214317349298309087837020638301300824229244199) := rfl
  have hBridge8 : q11EdgeS003G012082P06LogP6 = N3.frac (71168723655029637223234597151109645449109841233977547522462284955725259248616038337885491020599477225543904225502285400390625) (11124436316175322616797463590722836754359202847604571861794135964548286425003680869483063424539941720883406702415680353531122512000165926009761446881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1074139468361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1074139468360 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G012082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2173651096137 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2173651096136 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-25372159415 : Int) * 1 < (0 : Int) * 2173651096137 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25372159414 rfl
  have hBridge16 : q11EdgeS003G012082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G012082P06LogY) = N3.frac (25372159415) (2173651096137) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-25372159415) (2173651096137))
  have hInt18 : (2173651096137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6714679779426383768374945198777542819925605758774323277654433266644876230607923214317349298309087837020638301300824229244199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14595371062759108459226224346530111302950746962353527398083953468340152818975609084678034674445856577568524851913942258878221327398559263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-25372159415 : Int) * (6714984761807461051396716727669016232834112771064199462208088885858137784884033687060669849582455728234483218487388597581524 : Int) * (14595371062759108459226224346530111302950746962353527398083953468340152818975609084678034674445856577568524851913942258878221327398559263 : Int) = (-170373663845874705332441005222015421215689866477528267954500899114482410953112679996333538200290137923945224719604298664891710386648460 : Int) * 2173651096137 * 6714679779426383768374945198777542819925605758774323277654433266644876230607923214317349298309087837020638301300824229244199 := rfl
  have hBridge22 : (q11EdgeS003G012082P06LogY * q11EdgeS003G012082P06LogH0) = N3.frac (-170373663845874705332441005222015421215689866477528267954500899114482410953112679996333538200290137923945224719604298664891710386648460) (14595371062759108459226224346530111302950746962353527398083953468340152818975609084678034674445856577568524851913942258878221327398559263) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (14595371062759108459226224346530111302950746962353527398083953468340152818975609084678034674445856577568524851913942258878221327398559263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14595371062759108459226224346530111302950746962353527398083953468340152818975609084678034674445856577568524851913942258878221327398559263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-170373663845874705332441005222015421215689866477528267954500899114482410953112679996333538200290137923945224719604298664891710386648460 : Int) * (14595371062759108459226224346530111302950746962353527398083953468340152818975609084678034674445856577568524851913942258878221327398559263 : Int) = (-340747327691749410664882010444030842431379732955056535909001798228964821906225359992667076400580275847890449439208597329783420773296920 : Int) * 1 * 14595371062759108459226224346530111302950746962353527398083953468340152818975609084678034674445856577568524851913942258878221327398559263 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G012082P06LogY * q11EdgeS003G012082P06LogH0)) = N3.frac (-340747327691749410664882010444030842431379732955056535909001798228964821906225359992667076400580275847890449439208597329783420773296920) (14595371062759108459226224346530111302950746962353527398083953468340152818975609084678034674445856577568524851913942258878221327398559263) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2173651096137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11124436316175322616797463590722836754359202847604571861794135964548286425003680869483063424539941720883406702415680353531122512000165926009761446881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24180643192560740309471413942496042055270992682729209392121410510779196559774287966211598045307937306536315082680616166269540126753197601396995607574768749798697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25372159415 : Int) * (71168723655029637223234597151109645449109841233977547522462284955725259248616038337885491020599477225543904225502285400390625 : Int) * (24180643192560740309471413942496042055270992682729209392121410510779196559774287966211598045307937306536315082680616166269540126753197601396995607574768749798697 : Int) = (1805704201937493422177526140861258768478944161633818650270651387221817494598089242834582312190200985032161848090936093625538040771484375 : Int) * 2173651096137 * 11124436316175322616797463590722836754359202847604571861794135964548286425003680869483063424539941720883406702415680353531122512000165926009761446881 := rfl
  have hBridge32 : ((-q11EdgeS003G012082P06LogY) * q11EdgeS003G012082P06LogP6) = N3.frac (1805704201937493422177526140861258768478944161633818650270651387221817494598089242834582312190200985032161848090936093625538040771484375) (24180643192560740309471413942496042055270992682729209392121410510779196559774287966211598045307937306536315082680616166269540126753197601396995607574768749798697) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2173651096137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2173651096137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4724759087737581616322769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-25372159415 : Int) * (-25372159415 : Int) * (4724759087737581616322769 : Int) = (643746473380173142225 : Int) * 2173651096137 * 2173651096137 := rfl
  have hBridge37 : (q11EdgeS003G012082P06LogY * q11EdgeS003G012082P06LogY) = N3.frac (643746473380173142225) (4724759087737581616322769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G012082P06LogY ^ 2) = (q11EdgeS003G012082P06LogY * q11EdgeS003G012082P06LogY) := pow_two q11EdgeS003G012082P06LogY
  have hBridge39 : (q11EdgeS003G012082P06LogY ^ 2) = N3.frac (643746473380173142225) (4724759087737581616322769) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4724759087737581616322769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4724759087737581616322769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4724759087737581616322769 - (643746473380173142225 : Int) * 1) * (4724759087737581616322769 : Int) = (4724115341264201443180544 : Int) * 1 * 4724759087737581616322769 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G012082P06LogY ^ 2)) = N3.frac (4724115341264201443180544) (4724759087737581616322769) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (24180643192560740309471413942496042055270992682729209392121410510779196559774287966211598045307937306536315082680616166269540126753197601396995607574768749798697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4724759087737581616322769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (24177348589917470081464280845318367175720071793851774162529523704156140430156762444044226589645765342191650540799267131585890865427918107733289971804746412982272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4724115341264201443180544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1805704201937493422177526140861258768478944161633818650270651387221817494598089242834582312190200985032161848090936093625538040771484375 : Int) * 4724759087737581616322769 * (24177348589917470081464280845318367175720071793851774162529523704156140430156762444044226589645765342191650540799267131585890865427918107733289971804746412982272 : Int) = (1805704201937493422177526140861258768478944161633818650270651387221817494598089242834582312190200985032161848090936093625538040771484375 : Int) * 24180643192560740309471413942496042055270992682729209392121410510779196559774287966211598045307937306536315082680616166269540126753197601396995607574768749798697 * (4724115341264201443180544 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G012082P06LogY) * q11EdgeS003G012082P06LogP6) / ((1 : Rat) - (q11EdgeS003G012082P06LogY ^ 2))) = N3.frac (1805704201937493422177526140861258768478944161633818650270651387221817494598089242834582312190200985032161848090936093625538040771484375) (24177348589917470081464280845318367175720071793851774162529523704156140430156762444044226589645765342191650540799267131585890865427918107733289971804746412982272) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24177348589917470081464280845318367175720071793851774162529523704156140430156762444044226589645765342191650540799267131585890865427918107733289971804746412982272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (12088674294958735040732140422659183587860035896925887081264761852078070215078381222022113294822882671095825270399633565792945432713959053866644985902373206491136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1805704201937493422177526140861258768478944161633818650270651387221817494598089242834582312190200985032161848090936093625538040771484375 : Int) * (12088674294958735040732140422659183587860035896925887081264761852078070215078381222022113294822882671095825270399633565792945432713959053866644985902373206491136 : Int) = (1805704201937493422177526140861258768478944161633818650270651387221817494598089242834582312190200985032161848090936093625538040771484375 : Int) * 1 * 24177348589917470081464280845318367175720071793851774162529523704156140430156762444044226589645765342191650540799267131585890865427918107733289971804746412982272 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G012082P06LogY) * q11EdgeS003G012082P06LogP6) / ((1 : Rat) - (q11EdgeS003G012082P06LogY ^ 2)))) = N3.frac (1805704201937493422177526140861258768478944161633818650270651387221817494598089242834582312190200985032161848090936093625538040771484375) (12088674294958735040732140422659183587860035896925887081264761852078070215078381222022113294822882671095825270399633565792945432713959053866644985902373206491136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G012082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G012082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G012082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G012082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((537069734181 : Int) * 1099511627776 - (1074139468361 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G012082P06LogUp - q11EdgeS003G012082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1074139468361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1074139468361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1074139468361 : Int) = (1 : Int) * 1099511627776 * (1074139468361 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G012082P06LogUp - q11EdgeS003G012082P06LogDown) / q11EdgeS003G012082P06LogDown) = N3.frac (1) (1074139468361) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (14595371062759108459226224346530111302950746962353527398083953468340152818975609084678034674445856577568524851913942258878221327398559263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (12088674294958735040732140422659183587860035896925887081264761852078070215078381222022113294822882671095825270399633565792945432713959053866644985902373206491136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (930827920711822598136374812544757136265222764063293305257386662610011406561035354095702723701361965674378545820771784566056798318974847147731663914482736899817472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-340747327691749410664882010444030842431379732955056535909001798228964821906225359992667076400580275847890449439208597329783420773296920 : Int) * 12088674294958735040732140422659183587860035896925887081264761852078070215078381222022113294822882671095825270399633565792945432713959053866644985902373206491136 - (1805704201937493422177526140861258768478944161633818650270651387221817494598089242834582312190200985032161848090936093625538040771484375 : Int) * 14595371062759108459226224346530111302950746962353527398083953468340152818975609084678034674445856577568524851913942258878221327398559263) * (930827920711822598136374812544757136265222764063293305257386662610011406561035354095702723701361965674378545820771784566056798318974847147731663914482736899817472 : Int) = (-21731350656285541518107791775195069968663492048387159209499372122781070777720623317053724722789866618119516135093796549030513953474446100668090527125060072477355 : Int) * 14595371062759108459226224346530111302950746962353527398083953468340152818975609084678034674445856577568524851913942258878221327398559263 * 12088674294958735040732140422659183587860035896925887081264761852078070215078381222022113294822882671095825270399633565792945432713959053866644985902373206491136 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G012082P06LogY * q11EdgeS003G012082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G012082P06LogY) * q11EdgeS003G012082P06LogP6) / ((1 : Rat) - (q11EdgeS003G012082P06LogY ^ 2))))) = N3.frac (-21731350656285541518107791775195069968663492048387159209499372122781070777720623317053724722789866618119516135093796549030513953474446100668090527125060072477355) (930827920711822598136374812544757136265222764063293305257386662610011406561035354095702723701361965674378545820771784566056798318974847147731663914482736899817472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G012082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (930827920711822598136374812544757136265222764063293305257386662610011406561035354095702723701361965674378545820771784566056798318974847147731663914482736899817472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (443853340488349246090114027283075874455081350356718685749715167336469367294805218742228853083306296193303368482957737238911055716979430745950538594476097536000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-21731350656285541518107791775195069968663492048387159209499372122781070777720623317053724722789866618119516135093796549030513953474446100668090527125060072477355 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 930827920711822598136374812544757136265222764063293305257386662610011406561035354095702723701361965674378545820771784566056798318974847147731663914482736899817472) * (443853340488349246090114027283075874455081350356718685749715167336469367294805218742228853083306296193303368482957737238911055716979430745950538594476097536000000000000000000000 : Int) = (297293376050753885801962810786589243312602427845496620770640432939210788282330680896474072253285771322890070212807740810059475257747482634080835323468826593683413397027138562137 : Int) * 930827920711822598136374812544757136265222764063293305257386662610011406561035354095702723701361965674378545820771784566056798318974847147731663914482736899817472 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G012082P06LogY * q11EdgeS003G012082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G012082P06LogY) * q11EdgeS003G012082P06LogP6) / ((1 : Rat) - (q11EdgeS003G012082P06LogY ^ 2))))) + ((q11EdgeS003G012082P06LogK : Rat) * L2.lo)) = N3.frac (297293376050753885801962810786589243312602427845496620770640432939210788282330680896474072253285771322890070212807740810059475257747482634080835323468826593683413397027138562137) (443853340488349246090114027283075874455081350356718685749715167336469367294805218742228853083306296193303368482957737238911055716979430745950538594476097536000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (14595371062759108459226224346530111302950746962353527398083953468340152818975609084678034674445856577568524851913942258878221327398559263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (12088674294958735040732140422659183587860035896925887081264761852078070215078381222022113294822882671095825270399633565792945432713959053866644985902373206491136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (930827920711822598136374812544757136265222764063293305257386662610011406561035354095702723701361965674378545820771784566056798318974847147731663914482736899817472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-340747327691749410664882010444030842431379732955056535909001798228964821906225359992667076400580275847890449439208597329783420773296920 : Int) * 12088674294958735040732140422659183587860035896925887081264761852078070215078381222022113294822882671095825270399633565792945432713959053866644985902373206491136 + (1805704201937493422177526140861258768478944161633818650270651387221817494598089242834582312190200985032161848090936093625538040771484375 : Int) * 14595371062759108459226224346530111302950746962353527398083953468340152818975609084678034674445856577568524851913942258878221327398559263) * (930827920711822598136374812544757136265222764063293305257386662610011406561035354095702723701361965674378545820771784566056798318974847147731663914482736899817472 : Int) = (-21731350656285541518107513696747971594676476709361466575649026365380179169648481636740092562895698512376119609417719258078819000549840096509672194266781263883605 : Int) * 14595371062759108459226224346530111302950746962353527398083953468340152818975609084678034674445856577568524851913942258878221327398559263 * 12088674294958735040732140422659183587860035896925887081264761852078070215078381222022113294822882671095825270399633565792945432713959053866644985902373206491136 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G012082P06LogY * q11EdgeS003G012082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G012082P06LogY) * q11EdgeS003G012082P06LogP6) / ((1 : Rat) - (q11EdgeS003G012082P06LogY ^ 2))))) = N3.frac (-21731350656285541518107513696747971594676476709361466575649026365380179169648481636740092562895698512376119609417719258078819000549840096509672194266781263883605) (930827920711822598136374812544757136265222764063293305257386662610011406561035354095702723701361965674378545820771784566056798318974847147731663914482736899817472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (930827920711822598136374812544757136265222764063293305257386662610011406561035354095702723701361965674378545820771784566056798318974847147731663914482736899817472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1074139468361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (930827920711822598136374812544757136265222764063293305257386662610011406561035354095702723701361965674378545820771784566056798318974847147731663914482736899817472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-21731350656285541518107513696747971594676476709361466575649026365380179169648481636740092562895698512376119609417719258078819000549840096509672194266781263883605 : Int) * 1074139468361 + (1 : Int) * 930827920711822598136374812544757136265222764063293305257386662610011406561035354095702723701361965674378545820771784566056798318974847147731663914482736899817472) * (930827920711822598136374812544757136265222764063293305257386662610011406561035354095702723701361965674378545820771784566056798318974847147731663914482736899817472 : Int) = (-21731350655418961387566227999376156302815762942251751644164275993102273282088555032170059344596786948784402773613144979000824568434902850459718370836751287872853 : Int) * 930827920711822598136374812544757136265222764063293305257386662610011406561035354095702723701361965674378545820771784566056798318974847147731663914482736899817472 * 1074139468361 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G012082P06LogY * q11EdgeS003G012082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G012082P06LogY) * q11EdgeS003G012082P06LogP6) / ((1 : Rat) - (q11EdgeS003G012082P06LogY ^ 2))))) + ((q11EdgeS003G012082P06LogUp - q11EdgeS003G012082P06LogDown) / q11EdgeS003G012082P06LogDown)) = N3.frac (-21731350655418961387566227999376156302815762942251751644164275993102273282088555032170059344596786948784402773613144979000824568434902850459718370836751287872853) (930827920711822598136374812544757136265222764063293305257386662610011406561035354095702723701361965674378545820771784566056798318974847147731663914482736899817472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G012082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (930827920711822598136374812544757136265222764063293305257386662610011406561035354095702723701361965674378545820771784566056798318974847147731663914482736899817472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (443853340488349246090114027283075874455081350356718685749715167336469367294805218742228853083306296193303368482957737238911055716979430745950538594476097536000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-21731350655418961387566227999376156302815762942251751644164275993102273282088555032170059344596786948784402773613144979000824568434902850459718370836751287872853 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 930827920711822598136374812544757136265222764063293305257386662610011406561035354095702723701361965674378545820771784566056798318974847147731663914482736899817472) * (443853340488349246090114027283075874455081350356718685749715167336469367294805218742228853083306296193303368482957737238911055716979430745950538594476097536000000000000000000000 : Int) = (297293376051167103409209396487831087615725951518878504726405355507409035620096114659736666850508154356371103578621002574444731038377744548703346688695230608152671545179720128423 : Int) * 930827920711822598136374812544757136265222764063293305257386662610011406561035354095702723701361965674378545820771784566056798318974847147731663914482736899817472 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G012082P06LogY * q11EdgeS003G012082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G012082P06LogY) * q11EdgeS003G012082P06LogP6) / ((1 : Rat) - (q11EdgeS003G012082P06LogY ^ 2))))) + ((q11EdgeS003G012082P06LogUp - q11EdgeS003G012082P06LogDown) / q11EdgeS003G012082P06LogDown)) + ((q11EdgeS003G012082P06LogK : Rat) * L2.hi)) = N3.frac (297293376051167103409209396487831087615725951518878504726405355507409035620096114659736666850508154356371103578621002574444731038377744548703346688695230608152671545179720128423) (443853340488349246090114027283075874455081350356718685749715167336469367294805218742228853083306296193303368482957737238911055716979430745950538594476097536000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (443853340488349246090114027283075874455081350356718685749715167336469367294805218742228853083306296193303368482957737238911055716979430745950538594476097536000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (736453900445 : Int) * 443853340488349246090114027283075874455081350356718685749715167336469367294805218742228853083306296193303368482957737238911055716979430745950538594476097536000000000000000000000 ≤ (297293376050753885801962810786589243312602427845496620770640432939210788282330680896474072253285771322890070212807740810059475257747482634080835323468826593683413397027138562137 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 399456007633703916350655986407818435148509902642259938274294641564892482332778236169888243545840579959861721714126668816113999473481383122578861104073420257234879702752991117312 rfl
  have hInt115 : (297293376050753885801962810786589243312602427845496620770640432939210788282330680896474072253285771322890070212807740810059475257747482634080835323468826593683413397027138562137 : Int) * 1099511627776 < ((736453900445 : Int)+1) * 443853340488349246090114027283075874455081350356718685749715167336469367294805218742228853083306296193303368482957737238911055716979430745950538594476097536000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44397332854645329739458040875257439306571447714458747475420525771576884962026982572340609537465716233441646768831068422797056243498047623371677490402677278765120297247008882687 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G012082P06LogY * q11EdgeS003G012082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G012082P06LogY) * q11EdgeS003G012082P06LogP6) / ((1 : Rat) - (q11EdgeS003G012082P06LogY ^ 2))))) + ((q11EdgeS003G012082P06LogK : Rat) * L2.lo))) = N3.frac (736453900445) 1099511627776 := root129_rdn_cert (736453900445 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (443853340488349246090114027283075874455081350356718685749715167336469367294805218742228853083306296193303368482957737238911055716979430745950538594476097536000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((736453900447 : Int)-1) * 443853340488349246090114027283075874455081350356718685749715167336469367294805218742228853083306296193303368482957737238911055716979430745950538594476097536000000000000000000000 < (297293376051167103409209396487831087615725951518878504726405355507409035620096114659736666850508154356371103578621002574444731038377744548703346688695230608152671545179720128423 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 409940231114751968051248613496440436010414743358169244686832776045153670549537831552824847867029987434465865838383298912095792708317760129771843233712405907631204866484493877247 rfl
  have hInt119 : (297293376051167103409209396487831087615725951518878504726405355507409035620096114659736666850508154356371103578621002574444731038377744548703346688695230608152671545179720128423 : Int) * 1099511627776 ≤ (736453900447 : Int) * 443853340488349246090114027283075874455081350356718685749715167336469367294805218742228853083306296193303368482957737238911055716979430745950538594476097536000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33913109373597278038865413786635438444666606998549441062882391291315696745267387189404005216276308758837502644574438326815263008661670616178695360763691628368795133515506122752 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G012082P06LogY * q11EdgeS003G012082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G012082P06LogY) * q11EdgeS003G012082P06LogP6) / ((1 : Rat) - (q11EdgeS003G012082P06LogY ^ 2))))) + ((q11EdgeS003G012082P06LogUp - q11EdgeS003G012082P06LogDown) / q11EdgeS003G012082P06LogDown)) + ((q11EdgeS003G012082P06LogK : Rat) * L2.hi))) = N3.frac (736453900447) 1099511627776 := root129_rup_cert (736453900447 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G012082P06LogPositive.lo = N3.frac (736453900445) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G012082P06LogPositive.hi = N3.frac (736453900447) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (736453900445 : Int) * 1099511627776 = (736453900445 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G012082P06LogY * q11EdgeS003G012082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G012082P06LogY) * q11EdgeS003G012082P06LogP6) / ((1 : Rat) - (q11EdgeS003G012082P06LogY ^ 2))))) + ((q11EdgeS003G012082P06LogK : Rat) * L2.lo))) = q11EdgeS003G012082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (736453900447 : Int) * 1099511627776 = (736453900447 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G012082P06LogY * q11EdgeS003G012082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G012082P06LogY) * q11EdgeS003G012082P06LogP6) / ((1 : Rat) - (q11EdgeS003G012082P06LogY ^ 2))))) + ((q11EdgeS003G012082P06LogUp - q11EdgeS003G012082P06LogDown) / q11EdgeS003G012082P06LogDown)) + ((q11EdgeS003G012082P06LogK : Rat) * L2.hi))) = q11EdgeS003G012082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G012082P06LogValue : QI := ⟨((736453900445 : Rat) / 1099511627776), ((736453900447 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G012082P06LogValue_exact : logI q11EdgeS003G012082P06LogArgument = q11EdgeS003G012082P06LogValue := by
  refine q11LogI082_exact q11EdgeS003G012082P06LogArgument q11EdgeS003G012082P06LogK q11EdgeS003G012082P06LogPositive q11EdgeS003G012082P06LogValue q11EdgeS003G012082P06LogK_exact q11EdgeS003G012082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082P06LogArgument = N3.frac (50089361689001817841867956794419540832781841) (25636259176358429956649613388488696025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25636259176358429956649613388488696025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25636259176358429956649613388488696024999999 rfl
  have hInt7 : (0 : Int) * 25636259176358429956649613388488696025000000 < (50089361689001817841867956794419540832781841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50089361689001817841867956794419540832781840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G012082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G012082P06LogPositive.lo = N3.frac (736453900445) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G012082P06LogPositive.hi = N3.frac (736453900447) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G012082P06LogValue.lo = N3.frac (736453900445) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G012082P06LogValue.hi = N3.frac (736453900447) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (736453900445 : Int) * 1099511627776 = (736453900445 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G012082P06LogPositive.lo = q11EdgeS003G012082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (736453900447 : Int) * 1099511627776 = (736453900447 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G012082P06LogPositive.hi = q11EdgeS003G012082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G012082P06AtanMagnitude : Rat := ((6959277267468383711721 : Rat) / 1287564213350000000000)
def q11EdgeS003G012082P06AtanReduced : Rat := ((1287564213350000000000 : Rat) / 6959277267468383711721)
def q11EdgeS003G012082P06AtanRatio : Rat := ((-1809020414068383711721 : Rat) / 29124673283223534846884)
def q11EdgeS003G012082P06AtanDown : Rat := ((-17073487493 : Rat) / 274877906944)
def q11EdgeS003G012082P06AtanUp : Rat := ((-68293949971 : Rat) / 1099511627776)
def q11EdgeS003G012082P06AtanIndex : Nat := 1
theorem q11EdgeS003G012082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G012082P06AtanArgument = q11EdgeS003G012082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS003G012082P06AtanArgument = N3.frac (6959277267468383711721) (1287564213350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1287564213350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1287564213349999999999 rfl
  have hInt5 : (0 : Int) * 1287564213350000000000 ≤ (6959277267468383711721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6959277267468383711721 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G012082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G012082P06AtanMagnitude = N3.frac (6959277267468383711721) (1287564213350000000000) := rfl
  have hInt8 : (1287564213350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1287564213350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6959277267468383711721 : Int) * 1287564213350000000000 = (6959277267468383711721 : Int) * 1287564213350000000000 := rfl
  have hBridge11 : q11EdgeS003G012082P06AtanArgument = q11EdgeS003G012082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G012082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS003G012082P06AtanMagnitude = q11EdgeS003G012082P06AtanReduced := by
  have hBridge1 : q11EdgeS003G012082P06AtanMagnitude = N3.frac (6959277267468383711721) (1287564213350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1287564213350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1287564213349999999999 rfl
  have hInt5 : (1 : Int) * 1287564213350000000000 < (6959277267468383711721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5671713054118383711720 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G012082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1287564213350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6959277267468383711721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6959277267468383711721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1287564213350000000000 * (6959277267468383711721 : Int) = (1287564213350000000000 : Int) * 1 * (6959277267468383711721 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G012082P06AtanMagnitude) = N3.frac (1287564213350000000000) (6959277267468383711721) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G012082P06AtanReduced = N3.frac (1287564213350000000000) (6959277267468383711721) := rfl
  have hInt14 : (6959277267468383711721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (6959277267468383711721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1287564213350000000000 : Int) * 6959277267468383711721 = (1287564213350000000000 : Int) * 6959277267468383711721 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G012082P06AtanMagnitude) = q11EdgeS003G012082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G012082P06AtanIndex_exact : atIdx q11EdgeS003G012082P06AtanReduced = q11EdgeS003G012082P06AtanIndex := by
  have hBridge1 : q11EdgeS003G012082P06AtanReduced = N3.frac (1287564213350000000000) (6959277267468383711721) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (6959277267468383711721 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6959277267468383711720 rfl
  have hInt12 : (1 : Int) * 6959277267468383711721 ≤ (1287564213350000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3341236439331616288279 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G012082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (6959277267468383711721 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6959277267468383711720 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1287564213350000000000 : Int) * 8 < (3 : Int) * 6959277267468383711721 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10577318095605151135162 rfl
  have hBridge25 : q11EdgeS003G012082P06AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G012082P06AtanIndex]
theorem q11EdgeS003G012082P06AtanRatio_exact : (q11EdgeS003G012082P06AtanReduced - (q11EdgeS003G012082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS003G012082P06AtanReduced * ((q11EdgeS003G012082P06AtanIndex : Rat) / 4)) = q11EdgeS003G012082P06AtanRatio := by
  have hBridge1 : q11EdgeS003G012082P06AtanReduced = N3.frac (1287564213350000000000) (6959277267468383711721) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G012082P06AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G012082P06AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G012082P06AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G012082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6959277267468383711721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27837109069873534846884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1287564213350000000000 : Int) * 4 - (1 : Int) * 6959277267468383711721) * (27837109069873534846884 : Int) = (-1809020414068383711721 : Int) * 6959277267468383711721 * 4 := rfl
  have hBridge16 : (q11EdgeS003G012082P06AtanReduced - ((q11EdgeS003G012082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1809020414068383711721) (27837109069873534846884) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6959277267468383711721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6959277267468383711721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1287564213350000000000 : Int) * (1 : Int) * (6959277267468383711721 : Int) = (321891053337500000000 : Int) * 6959277267468383711721 * 4 := rfl
  have hBridge22 : (q11EdgeS003G012082P06AtanReduced * ((q11EdgeS003G012082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (321891053337500000000) (6959277267468383711721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6959277267468383711721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6959277267468383711721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 6959277267468383711721 + (321891053337500000000 : Int) * 1) * (6959277267468383711721 : Int) = (7281168320805883711721 : Int) * 1 * 6959277267468383711721 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G012082P06AtanReduced * ((q11EdgeS003G012082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (7281168320805883711721) (6959277267468383711721) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (27837109069873534846884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6959277267468383711721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29124673283223534846884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7281168320805883711721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1809020414068383711721 : Int) * 6959277267468383711721 * (29124673283223534846884 : Int) = (-1809020414068383711721 : Int) * 27837109069873534846884 * (7281168320805883711721 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G012082P06AtanReduced - ((q11EdgeS003G012082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G012082P06AtanReduced * ((q11EdgeS003G012082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1809020414068383711721) (29124673283223534846884) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G012082P06AtanRatio = N3.frac (-1809020414068383711721) (29124673283223534846884) := rfl
  have hInt35 : (29124673283223534846884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (29124673283223534846884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1809020414068383711721 : Int) * 29124673283223534846884 = (-1809020414068383711721 : Int) * 29124673283223534846884 := rfl
  have hBridge38 : ((q11EdgeS003G012082P06AtanReduced - ((q11EdgeS003G012082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G012082P06AtanReduced * ((q11EdgeS003G012082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G012082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G012082P06AtanDown_exact : rdn q11EdgeS003G012082P06AtanRatio = q11EdgeS003G012082P06AtanDown := by
  have hBridge1 : q11EdgeS003G012082P06AtanRatio = N3.frac (-1809020414068383711721) (29124673283223534846884) := rfl
  have hInt2 : 0 < (29124673283223534846884 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-68293949972 : Int) * 29124673283223534846884 ≤ (-1809020414068383711721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2970970274373135724752 rfl
  have hInt4 : (-1809020414068383711721 : Int) * 1099511627776 < ((-68293949972 : Int)+1) * 29124673283223534846884 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26153703008850399122131 rfl
  have hBridge5 : (rdn q11EdgeS003G012082P06AtanRatio) = N3.frac (-68293949972) 1099511627776 := root129_rdn_cert (-68293949972 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G012082P06AtanDown = N3.frac (-17073487493) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-68293949972 : Int) * 274877906944 = (-17073487493 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G012082P06AtanRatio) = q11EdgeS003G012082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G012082P06AtanUp_exact : rup q11EdgeS003G012082P06AtanRatio = q11EdgeS003G012082P06AtanUp := by
  have hBridge1 : q11EdgeS003G012082P06AtanRatio = N3.frac (-1809020414068383711721) (29124673283223534846884) := rfl
  have hInt2 : 0 < (29124673283223534846884 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-68293949971 : Int)-1) * 29124673283223534846884 < (-1809020414068383711721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2970970274373135724751 rfl
  have hInt4 : (-1809020414068383711721 : Int) * 1099511627776 ≤ (-68293949971 : Int) * 29124673283223534846884 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26153703008850399122132 rfl
  have hBridge5 : (rup q11EdgeS003G012082P06AtanRatio) = N3.frac (-68293949971) 1099511627776 := root129_rup_cert (-68293949971 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G012082P06AtanUp = N3.frac (-68293949971) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-68293949971 : Int) * 1099511627776 = (-68293949971 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G012082P06AtanRatio) = q11EdgeS003G012082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G012082P06AtanH0 : Rat := ((8522048799239274768848167620350854038602999473451422901190332756561039923690028888268724451202089975376545438892834973 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS003G012082P06AtanH1 : Rat := ((37557524424439218381093067712637353664258397558014989006741474667498558471749644608819928504283 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS003G012082P06AtanH2 : Rat := ((298110576949505821634830674485533263794071122142713408570128554653193453 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS003G012082P06AtanH3 : Rat := ((563499482551671954097871407716881688456234764239 : Rat) / (693 * 2 ^ 152))
def q11EdgeS003G012082P06AtanH4 : Rat := ((828512965208494910785055 : Rat) / (99 * 2 ^ 76))
def q11EdgeS003G012082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G012082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G012082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G012082P06AtanP1 : Rat := ((291503975173627425049 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G012082P06AtanP2 : Rat := ((84974567542026794171742622279146112652401 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G012082P06AtanP3 : Rat := ((24770424227160705414544252433898643627463844024249465217392649 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G012082P06AtanP4 : Rat := ((7220677128954473568076951527326630028474602275138955558771996879790949655451064801 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G012082P06AtanP5 : Rat := ((2104856086535524216137435843272566277030020280357775965057157091487485796314830781564446103022869600249 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G012082P06AtanP6 : Rat := ((613573916393510030116699883534757196366055718197820932524392107645335958285075800299498119637624961095047913625133839237201 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G012082P06AtanH6_exact : hsum (-q11EdgeS003G012082P06AtanDown ^ 2) 6 0 = q11EdgeS003G012082P06AtanH6 := by
  have hBridge1 : q11EdgeS003G012082P06AtanDown = N3.frac (-17073487493) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17073487493 : Int) * (-17073487493 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (291503975173627425049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G012082P06AtanDown * q11EdgeS003G012082P06AtanDown) = N3.frac (291503975173627425049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P06AtanDown ^ 2) = (q11EdgeS003G012082P06AtanDown * q11EdgeS003G012082P06AtanDown) := pow_two q11EdgeS003G012082P06AtanDown
  have hBridge8 : (q11EdgeS003G012082P06AtanDown ^ 2) = N3.frac (291503975173627425049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082P06AtanDown ^ 2)) = N3.frac (-291503975173627425049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (291503975173627425049) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G012082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G012082P06AtanH5_exact : hsum (-q11EdgeS003G012082P06AtanDown ^ 2) 5 1 = q11EdgeS003G012082P06AtanH5 := by
  have hBridge1 : q11EdgeS003G012082P06AtanDown = N3.frac (-17073487493) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17073487493 : Int) * (-17073487493 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (291503975173627425049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G012082P06AtanDown * q11EdgeS003G012082P06AtanDown) = N3.frac (291503975173627425049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P06AtanDown ^ 2) = (q11EdgeS003G012082P06AtanDown * q11EdgeS003G012082P06AtanDown) := pow_two q11EdgeS003G012082P06AtanDown
  have hBridge8 : (q11EdgeS003G012082P06AtanDown ^ 2) = N3.frac (291503975173627425049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082P06AtanDown ^ 2)) = N3.frac (-291503975173627425049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (291503975173627425049) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-291503975173627425049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G012082P06AtanDown ^ 2)) * q11EdgeS003G012082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G012082P06AtanDown ^ 2)) * q11EdgeS003G012082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G012082P06AtanDown ^ 2)) * q11EdgeS003G012082P06AtanH6)) = q11EdgeS003G012082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082P06AtanDown ^ 2) 5 0 q11EdgeS003G012082P06AtanH6 q11EdgeS003G012082P06AtanH5 q11EdgeS003G012082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_dca3cd5d18008db3 : q11EdgeS003G012082P06AtanH4 = N3.frac (828512965208494910785055) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G012082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P06AtanH4_exact : hsum (-q11EdgeS003G012082P06AtanDown ^ 2) 4 2 = q11EdgeS003G012082P06AtanH4 := by
  have hBridge1 : q11EdgeS003G012082P06AtanDown = N3.frac (-17073487493) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17073487493 : Int) * (-17073487493 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (291503975173627425049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G012082P06AtanDown * q11EdgeS003G012082P06AtanDown) = N3.frac (291503975173627425049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P06AtanDown ^ 2) = (q11EdgeS003G012082P06AtanDown * q11EdgeS003G012082P06AtanDown) := pow_two q11EdgeS003G012082P06AtanDown
  have hBridge8 : (q11EdgeS003G012082P06AtanDown ^ 2) = N3.frac (291503975173627425049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082P06AtanDown ^ 2)) = N3.frac (-291503975173627425049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (291503975173627425049) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082P06AtanH4 = N3.frac (828512965208494910785055) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_dca3cd5d18008db3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-291503975173627425049 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-291503975173627425049 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G012082P06AtanDown ^ 2)) * q11EdgeS003G012082P06AtanH5) = N3.frac (-291503975173627425049) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-291503975173627425049 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (828512965208494910785055 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G012082P06AtanDown ^ 2)) * q11EdgeS003G012082P06AtanH5)) = N3.frac (828512965208494910785055) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (828512965208494910785055 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (828512965208494910785055 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G012082P06AtanDown ^ 2)) * q11EdgeS003G012082P06AtanH5)) = q11EdgeS003G012082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082P06AtanDown ^ 2) 4 1 q11EdgeS003G012082P06AtanH5 q11EdgeS003G012082P06AtanH4 q11EdgeS003G012082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c94f6bd12ac622a1 : q11EdgeS003G012082P06AtanH3 = N3.frac (563499482551671954097871407716881688456234764239) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G012082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P06AtanH3_exact : hsum (-q11EdgeS003G012082P06AtanDown ^ 2) 3 3 = q11EdgeS003G012082P06AtanH3 := by
  have hBridge1 : q11EdgeS003G012082P06AtanDown = N3.frac (-17073487493) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17073487493 : Int) * (-17073487493 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (291503975173627425049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G012082P06AtanDown * q11EdgeS003G012082P06AtanDown) = N3.frac (291503975173627425049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P06AtanDown ^ 2) = (q11EdgeS003G012082P06AtanDown * q11EdgeS003G012082P06AtanDown) := pow_two q11EdgeS003G012082P06AtanDown
  have hBridge8 : (q11EdgeS003G012082P06AtanDown ^ 2) = N3.frac (291503975173627425049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082P06AtanDown ^ 2)) = N3.frac (-291503975173627425049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (291503975173627425049) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082P06AtanH3 = N3.frac (563499482551671954097871407716881688456234764239) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_c94f6bd12ac622a1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082P06AtanH4 = N3.frac (828512965208494910785055) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_dca3cd5d18008db3
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-291503975173627425049 : Int) * (828512965208494910785055 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-241514822841165543029976597874055078761842695 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G012082P06AtanDown ^ 2)) * q11EdgeS003G012082P06AtanH4) = N3.frac (-241514822841165543029976597874055078761842695) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-241514822841165543029976597874055078761842695 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (563499482551671954097871407716881688456234764239 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G012082P06AtanDown ^ 2)) * q11EdgeS003G012082P06AtanH4)) = N3.frac (563499482551671954097871407716881688456234764239) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (563499482551671954097871407716881688456234764239 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (563499482551671954097871407716881688456234764239 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G012082P06AtanDown ^ 2)) * q11EdgeS003G012082P06AtanH4)) = q11EdgeS003G012082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082P06AtanDown ^ 2) 3 2 q11EdgeS003G012082P06AtanH4 q11EdgeS003G012082P06AtanH3 q11EdgeS003G012082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1633cfdf8aec14a3 : q11EdgeS003G012082P06AtanH2 = N3.frac (298110576949505821634830674485533263794071122142713408570128554653193453) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G012082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P06AtanH2_exact : hsum (-q11EdgeS003G012082P06AtanDown ^ 2) 2 4 = q11EdgeS003G012082P06AtanH2 := by
  have hBridge1 : q11EdgeS003G012082P06AtanDown = N3.frac (-17073487493) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17073487493 : Int) * (-17073487493 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (291503975173627425049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G012082P06AtanDown * q11EdgeS003G012082P06AtanDown) = N3.frac (291503975173627425049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P06AtanDown ^ 2) = (q11EdgeS003G012082P06AtanDown * q11EdgeS003G012082P06AtanDown) := pow_two q11EdgeS003G012082P06AtanDown
  have hBridge8 : (q11EdgeS003G012082P06AtanDown ^ 2) = N3.frac (291503975173627425049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082P06AtanDown ^ 2)) = N3.frac (-291503975173627425049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (291503975173627425049) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082P06AtanH2 = N3.frac (298110576949505821634830674485533263794071122142713408570128554653193453) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_1633cfdf8aec14a3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082P06AtanH3 = N3.frac (563499482551671954097871407716881688456234764239) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_c94f6bd12ac622a1
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-291503975173627425049 : Int) * (563499482551671954097871407716881688456234764239 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-164262339172094481687437759868080223043507042883291820069655158022711 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G012082P06AtanDown ^ 2)) * q11EdgeS003G012082P06AtanH3) = N3.frac (-164262339172094481687437759868080223043507042883291820069655158022711) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-164262339172094481687437759868080223043507042883291820069655158022711 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298110576949505821634830674485533263794071122142713408570128554653193453 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G012082P06AtanDown ^ 2)) * q11EdgeS003G012082P06AtanH3)) = N3.frac (298110576949505821634830674485533263794071122142713408570128554653193453) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298110576949505821634830674485533263794071122142713408570128554653193453 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298110576949505821634830674485533263794071122142713408570128554653193453 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G012082P06AtanDown ^ 2)) * q11EdgeS003G012082P06AtanH3)) = q11EdgeS003G012082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082P06AtanDown ^ 2) 2 3 q11EdgeS003G012082P06AtanH3 q11EdgeS003G012082P06AtanH2 q11EdgeS003G012082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_90b4c90b5792d1ce : q11EdgeS003G012082P06AtanH1 = N3.frac (37557524424439218381093067712637353664258397558014989006741474667498558471749644608819928504283) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G012082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P06AtanH1_exact : hsum (-q11EdgeS003G012082P06AtanDown ^ 2) 1 5 = q11EdgeS003G012082P06AtanH1 := by
  have hBridge1 : q11EdgeS003G012082P06AtanDown = N3.frac (-17073487493) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17073487493 : Int) * (-17073487493 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (291503975173627425049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G012082P06AtanDown * q11EdgeS003G012082P06AtanDown) = N3.frac (291503975173627425049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P06AtanDown ^ 2) = (q11EdgeS003G012082P06AtanDown * q11EdgeS003G012082P06AtanDown) := pow_two q11EdgeS003G012082P06AtanDown
  have hBridge8 : (q11EdgeS003G012082P06AtanDown ^ 2) = N3.frac (291503975173627425049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082P06AtanDown ^ 2)) = N3.frac (-291503975173627425049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (291503975173627425049) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082P06AtanH1 = N3.frac (37557524424439218381093067712637353664258397558014989006741474667498558471749644608819928504283) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_90b4c90b5792d1ce
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082P06AtanH2 = N3.frac (298110576949505821634830674485533263794071122142713408570128554653193453) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_1633cfdf8aec14a3
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-291503975173627425049 : Int) * (298110576949505821634830674485533263794071122142713408570128554653193453 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-86900418222084493147808609167954751972738356931512905014400836570407947876817721449255004197 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G012082P06AtanDown ^ 2)) * q11EdgeS003G012082P06AtanH2) = N3.frac (-86900418222084493147808609167954751972738356931512905014400836570407947876817721449255004197) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-86900418222084493147808609167954751972738356931512905014400836570407947876817721449255004197 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37557524424439218381093067712637353664258397558014989006741474667498558471749644608819928504283 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G012082P06AtanDown ^ 2)) * q11EdgeS003G012082P06AtanH2)) = N3.frac (37557524424439218381093067712637353664258397558014989006741474667498558471749644608819928504283) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37557524424439218381093067712637353664258397558014989006741474667498558471749644608819928504283 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37557524424439218381093067712637353664258397558014989006741474667498558471749644608819928504283 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G012082P06AtanDown ^ 2)) * q11EdgeS003G012082P06AtanH2)) = q11EdgeS003G012082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082P06AtanDown ^ 2) 1 4 q11EdgeS003G012082P06AtanH2 q11EdgeS003G012082P06AtanH1 q11EdgeS003G012082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_dfc421782823a170 : q11EdgeS003G012082P06AtanH0 = N3.frac (8522048799239274768848167620350854038602999473451422901190332756561039923690028888268724451202089975376545438892834973) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G012082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P06AtanH0_exact : hsum (-q11EdgeS003G012082P06AtanDown ^ 2) 0 6 = q11EdgeS003G012082P06AtanH0 := by
  have hBridge1 : q11EdgeS003G012082P06AtanDown = N3.frac (-17073487493) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17073487493 : Int) * (-17073487493 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (291503975173627425049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G012082P06AtanDown * q11EdgeS003G012082P06AtanDown) = N3.frac (291503975173627425049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P06AtanDown ^ 2) = (q11EdgeS003G012082P06AtanDown * q11EdgeS003G012082P06AtanDown) := pow_two q11EdgeS003G012082P06AtanDown
  have hBridge8 : (q11EdgeS003G012082P06AtanDown ^ 2) = N3.frac (291503975173627425049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082P06AtanDown ^ 2)) = N3.frac (-291503975173627425049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (291503975173627425049) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082P06AtanH0 = N3.frac (8522048799239274768848167620350854038602999473451422901190332756561039923690028888268724451202089975376545438892834973) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_dfc421782823a170
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082P06AtanH1 = N3.frac (37557524424439218381093067712637353664258397558014989006741474667498558471749644608819928504283) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_90b4c90b5792d1ce
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-291503975173627425049 : Int) * (37557524424439218381093067712637353664258397558014989006741474667498558471749644608819928504283 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-10948167667404635561012001336497326059581562308750392837219533795924197449835784765677584621424568085639935257984867 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G012082P06AtanDown ^ 2)) * q11EdgeS003G012082P06AtanH1) = N3.frac (-10948167667404635561012001336497326059581562308750392837219533795924197449835784765677584621424568085639935257984867) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-10948167667404635561012001336497326059581562308750392837219533795924197449835784765677584621424568085639935257984867 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8522048799239274768848167620350854038602999473451422901190332756561039923690028888268724451202089975376545438892834973 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G012082P06AtanDown ^ 2)) * q11EdgeS003G012082P06AtanH1)) = N3.frac (8522048799239274768848167620350854038602999473451422901190332756561039923690028888268724451202089975376545438892834973) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8522048799239274768848167620350854038602999473451422901190332756561039923690028888268724451202089975376545438892834973 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8522048799239274768848167620350854038602999473451422901190332756561039923690028888268724451202089975376545438892834973 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G012082P06AtanDown ^ 2)) * q11EdgeS003G012082P06AtanH1)) = q11EdgeS003G012082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082P06AtanDown ^ 2) 0 5 q11EdgeS003G012082P06AtanH1 q11EdgeS003G012082P06AtanH0 q11EdgeS003G012082P06AtanH1_exact hBridge33
theorem q11EdgeS003G012082P06AtanP0_exact : (q11EdgeS003G012082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G012082P06AtanP0 := by
  have hBridge1 : q11EdgeS003G012082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G012082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8231e9cb2a1a7b02 : q11EdgeS003G012082P06AtanP1 = N3.frac (291503975173627425049) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G012082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P06AtanP1_exact : (q11EdgeS003G012082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G012082P06AtanP1 := by
  have hBridge1 : q11EdgeS003G012082P06AtanP1 = N3.frac (291503975173627425049) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_8231e9cb2a1a7b02
  have hBridge2 : q11EdgeS003G012082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G012082P06AtanDown = N3.frac (-17073487493) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17073487493 : Int) * (-17073487493 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (291503975173627425049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G012082P06AtanDown * q11EdgeS003G012082P06AtanDown) = N3.frac (291503975173627425049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P06AtanDown ^ 2) = (q11EdgeS003G012082P06AtanDown * q11EdgeS003G012082P06AtanDown) := pow_two q11EdgeS003G012082P06AtanDown
  have hBridge10 : (q11EdgeS003G012082P06AtanDown ^ 2) = N3.frac (291503975173627425049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (291503975173627425049 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (291503975173627425049 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082P06AtanP0 * (q11EdgeS003G012082P06AtanDown ^ 2)) = N3.frac (291503975173627425049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (291503975173627425049 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (291503975173627425049 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082P06AtanP0 * (q11EdgeS003G012082P06AtanDown ^ 2)) = q11EdgeS003G012082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P06AtanDown ^ 2) 0 q11EdgeS003G012082P06AtanP0 q11EdgeS003G012082P06AtanP1 q11EdgeS003G012082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5417cb937e6c944e : q11EdgeS003G012082P06AtanP2 = N3.frac (84974567542026794171742622279146112652401) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G012082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P06AtanP2_exact : (q11EdgeS003G012082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G012082P06AtanP2 := by
  have hBridge1 : q11EdgeS003G012082P06AtanP2 = N3.frac (84974567542026794171742622279146112652401) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_5417cb937e6c944e
  have hBridge2 : q11EdgeS003G012082P06AtanP1 = N3.frac (291503975173627425049) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_8231e9cb2a1a7b02
  have hBridge3 : q11EdgeS003G012082P06AtanDown = N3.frac (-17073487493) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17073487493 : Int) * (-17073487493 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (291503975173627425049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G012082P06AtanDown * q11EdgeS003G012082P06AtanDown) = N3.frac (291503975173627425049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P06AtanDown ^ 2) = (q11EdgeS003G012082P06AtanDown * q11EdgeS003G012082P06AtanDown) := pow_two q11EdgeS003G012082P06AtanDown
  have hBridge10 : (q11EdgeS003G012082P06AtanDown ^ 2) = N3.frac (291503975173627425049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (291503975173627425049 : Int) * (291503975173627425049 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (84974567542026794171742622279146112652401 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082P06AtanP1 * (q11EdgeS003G012082P06AtanDown ^ 2)) = N3.frac (84974567542026794171742622279146112652401) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (84974567542026794171742622279146112652401 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (84974567542026794171742622279146112652401 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082P06AtanP1 * (q11EdgeS003G012082P06AtanDown ^ 2)) = q11EdgeS003G012082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P06AtanDown ^ 2) 1 q11EdgeS003G012082P06AtanP1 q11EdgeS003G012082P06AtanP2 q11EdgeS003G012082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_05b29f1688e5d2e9 : q11EdgeS003G012082P06AtanP3 = N3.frac (24770424227160705414544252433898643627463844024249465217392649) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G012082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P06AtanP3_exact : (q11EdgeS003G012082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G012082P06AtanP3 := by
  have hBridge1 : q11EdgeS003G012082P06AtanP3 = N3.frac (24770424227160705414544252433898643627463844024249465217392649) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_05b29f1688e5d2e9
  have hBridge2 : q11EdgeS003G012082P06AtanP2 = N3.frac (84974567542026794171742622279146112652401) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_5417cb937e6c944e
  have hBridge3 : q11EdgeS003G012082P06AtanDown = N3.frac (-17073487493) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17073487493 : Int) * (-17073487493 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (291503975173627425049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G012082P06AtanDown * q11EdgeS003G012082P06AtanDown) = N3.frac (291503975173627425049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P06AtanDown ^ 2) = (q11EdgeS003G012082P06AtanDown * q11EdgeS003G012082P06AtanDown) := pow_two q11EdgeS003G012082P06AtanDown
  have hBridge10 : (q11EdgeS003G012082P06AtanDown ^ 2) = N3.frac (291503975173627425049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (84974567542026794171742622279146112652401 : Int) * (291503975173627425049 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (24770424227160705414544252433898643627463844024249465217392649 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082P06AtanP2 * (q11EdgeS003G012082P06AtanDown ^ 2)) = N3.frac (24770424227160705414544252433898643627463844024249465217392649) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24770424227160705414544252433898643627463844024249465217392649 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (24770424227160705414544252433898643627463844024249465217392649 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082P06AtanP2 * (q11EdgeS003G012082P06AtanDown ^ 2)) = q11EdgeS003G012082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P06AtanDown ^ 2) 2 q11EdgeS003G012082P06AtanP2 q11EdgeS003G012082P06AtanP3 q11EdgeS003G012082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_438497755aaa7a40 : q11EdgeS003G012082P06AtanP4 = N3.frac (7220677128954473568076951527326630028474602275138955558771996879790949655451064801) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G012082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P06AtanP4_exact : (q11EdgeS003G012082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G012082P06AtanP4 := by
  have hBridge1 : q11EdgeS003G012082P06AtanP4 = N3.frac (7220677128954473568076951527326630028474602275138955558771996879790949655451064801) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_438497755aaa7a40
  have hBridge2 : q11EdgeS003G012082P06AtanP3 = N3.frac (24770424227160705414544252433898643627463844024249465217392649) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_05b29f1688e5d2e9
  have hBridge3 : q11EdgeS003G012082P06AtanDown = N3.frac (-17073487493) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17073487493 : Int) * (-17073487493 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (291503975173627425049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G012082P06AtanDown * q11EdgeS003G012082P06AtanDown) = N3.frac (291503975173627425049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P06AtanDown ^ 2) = (q11EdgeS003G012082P06AtanDown * q11EdgeS003G012082P06AtanDown) := pow_two q11EdgeS003G012082P06AtanDown
  have hBridge10 : (q11EdgeS003G012082P06AtanDown ^ 2) = N3.frac (291503975173627425049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24770424227160705414544252433898643627463844024249465217392649 : Int) * (291503975173627425049 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (7220677128954473568076951527326630028474602275138955558771996879790949655451064801 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082P06AtanP3 * (q11EdgeS003G012082P06AtanDown ^ 2)) = N3.frac (7220677128954473568076951527326630028474602275138955558771996879790949655451064801) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7220677128954473568076951527326630028474602275138955558771996879790949655451064801 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (7220677128954473568076951527326630028474602275138955558771996879790949655451064801 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082P06AtanP3 * (q11EdgeS003G012082P06AtanDown ^ 2)) = q11EdgeS003G012082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P06AtanDown ^ 2) 3 q11EdgeS003G012082P06AtanP3 q11EdgeS003G012082P06AtanP4 q11EdgeS003G012082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_57b645cfa48455f5 : q11EdgeS003G012082P06AtanP5 = N3.frac (2104856086535524216137435843272566277030020280357775965057157091487485796314830781564446103022869600249) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G012082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P06AtanP5_exact : (q11EdgeS003G012082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G012082P06AtanP5 := by
  have hBridge1 : q11EdgeS003G012082P06AtanP5 = N3.frac (2104856086535524216137435843272566277030020280357775965057157091487485796314830781564446103022869600249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_57b645cfa48455f5
  have hBridge2 : q11EdgeS003G012082P06AtanP4 = N3.frac (7220677128954473568076951527326630028474602275138955558771996879790949655451064801) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_438497755aaa7a40
  have hBridge3 : q11EdgeS003G012082P06AtanDown = N3.frac (-17073487493) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17073487493 : Int) * (-17073487493 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (291503975173627425049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G012082P06AtanDown * q11EdgeS003G012082P06AtanDown) = N3.frac (291503975173627425049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P06AtanDown ^ 2) = (q11EdgeS003G012082P06AtanDown * q11EdgeS003G012082P06AtanDown) := pow_two q11EdgeS003G012082P06AtanDown
  have hBridge10 : (q11EdgeS003G012082P06AtanDown ^ 2) = N3.frac (291503975173627425049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7220677128954473568076951527326630028474602275138955558771996879790949655451064801 : Int) * (291503975173627425049 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (2104856086535524216137435843272566277030020280357775965057157091487485796314830781564446103022869600249 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082P06AtanP4 * (q11EdgeS003G012082P06AtanDown ^ 2)) = N3.frac (2104856086535524216137435843272566277030020280357775965057157091487485796314830781564446103022869600249) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2104856086535524216137435843272566277030020280357775965057157091487485796314830781564446103022869600249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (2104856086535524216137435843272566277030020280357775965057157091487485796314830781564446103022869600249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082P06AtanP4 * (q11EdgeS003G012082P06AtanDown ^ 2)) = q11EdgeS003G012082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P06AtanDown ^ 2) 4 q11EdgeS003G012082P06AtanP4 q11EdgeS003G012082P06AtanP5 q11EdgeS003G012082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b05a183241327096 : q11EdgeS003G012082P06AtanP6 = N3.frac (613573916393510030116699883534757196366055718197820932524392107645335958285075800299498119637624961095047913625133839237201) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G012082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P06AtanP6_exact : (q11EdgeS003G012082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G012082P06AtanP6 := by
  have hBridge1 : q11EdgeS003G012082P06AtanP6 = N3.frac (613573916393510030116699883534757196366055718197820932524392107645335958285075800299498119637624961095047913625133839237201) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_b05a183241327096
  have hBridge2 : q11EdgeS003G012082P06AtanP5 = N3.frac (2104856086535524216137435843272566277030020280357775965057157091487485796314830781564446103022869600249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_57b645cfa48455f5
  have hBridge3 : q11EdgeS003G012082P06AtanDown = N3.frac (-17073487493) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17073487493 : Int) * (-17073487493 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (291503975173627425049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G012082P06AtanDown * q11EdgeS003G012082P06AtanDown) = N3.frac (291503975173627425049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P06AtanDown ^ 2) = (q11EdgeS003G012082P06AtanDown * q11EdgeS003G012082P06AtanDown) := pow_two q11EdgeS003G012082P06AtanDown
  have hBridge10 : (q11EdgeS003G012082P06AtanDown ^ 2) = N3.frac (291503975173627425049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2104856086535524216137435843272566277030020280357775965057157091487485796314830781564446103022869600249 : Int) * (291503975173627425049 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (613573916393510030116699883534757196366055718197820932524392107645335958285075800299498119637624961095047913625133839237201 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082P06AtanP5 * (q11EdgeS003G012082P06AtanDown ^ 2)) = N3.frac (613573916393510030116699883534757196366055718197820932524392107645335958285075800299498119637624961095047913625133839237201) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (613573916393510030116699883534757196366055718197820932524392107645335958285075800299498119637624961095047913625133839237201 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (613573916393510030116699883534757196366055718197820932524392107645335958285075800299498119637624961095047913625133839237201 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082P06AtanP5 * (q11EdgeS003G012082P06AtanDown ^ 2)) = q11EdgeS003G012082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P06AtanDown ^ 2) 5 q11EdgeS003G012082P06AtanP5 q11EdgeS003G012082P06AtanP6 q11EdgeS003G012082P06AtanP5_exact hBridge19
def q11EdgeS003G012082P06AtanSeries : QI := ⟨((-142918773417354680978012281138834750795224747343953725560889074476539439641751547582197139357858223134774647801822191806065399850452255535183398273934397 : Rat) / (45045 * 2 ^ 494)), ((-142918773415259219558898110047153238792966048512887292928141153052931771406315084729147363258218577033296630410586644965056014236155647257592436232690627 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS003G012082P06AtanShifted : QI := ⟨((40196289070567935957289438698040391525818584076014498782547358849408610271492133819087719264365929447598777328192759334291545963271962019030441699772211157813716996691 : Rat) / (4295825958251953125 * 2 ^ 494)), ((40196289070767774731371811348146613245223706154933090067476670501948147334662333424831256160021076405747296897316617105661843724068560835787408340247335420176695405997 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS003G012082P06AtanPositive : QI := ⟨((304935063152099489568810182909205119857119269192286713234331304174431669706864426029904946015892486242052505316558633329366071745633505576886538457281750218100312527443 : Rat) / (4295825958251953125 * 2 ^ 494)), ((304935063152299328343991142773756528061388329140080563708654722103036391344178771926635395958228385874875393545155108255743357038557946279021047707635574018054086569389 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS003G012082P06AtanValue : QI := ⟨((1525958263685 : Rat) / 1099511627776), ((1525958263687 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_e90acbda8df65da3 : q11EdgeS003G012082P06AtanSeries.lo = N3.frac (-142918773417354680978012281138834750795224747343953725560889074476539439641751547582197139357858223134774647801822191806065399850452255535183398273934397) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G012082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_510806d35795d68c : q11EdgeS003G012082P06AtanSeries.hi = N3.frac (-142918773415259219558898110047153238792966048512887292928141153052931771406315084729147363258218577033296630410586644965056014236155647257592436232690627) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G012082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P06AtanSeries_exact : atser q11EdgeS003G012082P06AtanRatio = q11EdgeS003G012082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G012082P06AtanRatio q11EdgeS003G012082P06AtanDown q11EdgeS003G012082P06AtanUp q11EdgeS003G012082P06AtanH0 q11EdgeS003G012082P06AtanP6 q11EdgeS003G012082P06AtanSeries
    q11EdgeS003G012082P06AtanDown_exact q11EdgeS003G012082P06AtanUp_exact q11EdgeS003G012082P06AtanH0_exact q11EdgeS003G012082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082P06AtanDown = N3.frac (-17073487493) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G012082P06AtanUp = N3.frac (-68293949971) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G012082P06AtanH0 = N3.frac (8522048799239274768848167620350854038602999473451422901190332756561039923690028888268724451202089975376545438892834973) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_dfc421782823a170
  have hBridge7 : q11EdgeS003G012082P06AtanP6 = N3.frac (613573916393510030116699883534757196366055718197820932524392107645335958285075800299498119637624961095047913625133839237201) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_b05a183241327096
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-17073487493 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17073487492 rfl
  have hBridge11 : q11EdgeS003G012082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-17073487493 : Int) * (8522048799239274768848167620350854038602999473451422901190332756561039923690028888268724451202089975376545438892834973 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (-145501093588547425680319655882027878699956850702258454446526921131653128828195382632664761340662172010052126516483013678828492689 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G012082P06AtanDown * q11EdgeS003G012082P06AtanH0) = N3.frac (-145501093588547425680319655882027878699956850702258454446526921131653128828195382632664761340662172010052126516483013678828492689) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G012082P06AtanDown) = N3.frac (17073487493) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-17073487493) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (17073487493 : Int) * (613573916393510030116699883534757196366055718197820932524392107645335958285075800299498119637624961095047913625133839237201 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (10475846587575621165567528791965233622947597354391628191308805567310553163563411404970446799810007465480912137514466894667423933827093 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G012082P06AtanDown) * q11EdgeS003G012082P06AtanP6) = N3.frac (10475846587575621165567528791965233622947597354391628191308805567310553163563411404970446799810007465480912137514466894667423933827093) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (10475846587575621165567528791965233622947597354391628191308805567310553163563411404970446799810007465480912137514466894667423933827093 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (10475846587575621165567528791965233622947597354391628191308805567310553163563411404970446799810007465480912137514466894667423933827093 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G012082P06AtanDown) * q11EdgeS003G012082P06AtanP6) / (13 : Rat)) = N3.frac (10475846587575621165567528791965233622947597354391628191308805567310553163563411404970446799810007465480912137514466894667423933827093) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-145501093588547425680319655882027878699956850702258454446526921131653128828195382632664761340662172010052126516483013678828492689 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (10475846587575621165567528791965233622947597354391628191308805567310553163563411404970446799810007465480912137514466894667423933827093 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-142918773417354680978012281138834750795224747343953725560889074476539439641751547582197139357858223134774647801822191806065399850452255535183398273934397 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G012082P06AtanDown * q11EdgeS003G012082P06AtanH0) - (((-q11EdgeS003G012082P06AtanDown) * q11EdgeS003G012082P06AtanP6) / (13 : Rat))) = N3.frac (-142918773417354680978012281138834750795224747343953725560889074476539439641751547582197139357858223134774647801822191806065399850452255535183398273934397) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-145501093588547425680319655882027878699956850702258454446526921131653128828195382632664761340662172010052126516483013678828492689 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (10475846587575621165567528791965233622947597354391628191308805567310553163563411404970446799810007465480912137514466894667423933827093 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-142918773417354608380395429239780073412250219024884718534039408542556073871728966120063715863417186689578325118470456023344286875196675489935536852179907 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G012082P06AtanDown * q11EdgeS003G012082P06AtanH0) + (((-q11EdgeS003G012082P06AtanDown) * q11EdgeS003G012082P06AtanP6) / (13 : Rat))) = N3.frac (-142918773417354608380395429239780073412250219024884718534039408542556073871728966120063715863417186689578325118470456023344286875196675489935536852179907) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-68293949971 : Int) * 274877906944 - (-17073487493 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS003G012082P06AtanUp - q11EdgeS003G012082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-142918773417354608380395429239780073412250219024884718534039408542556073871728966120063715863417186689578325118470456023344286875196675489935536852179907 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-142918773415259219558898110047153238792966048512887292928141153052931771406315084729147363258218577033296630410586644965056014236155647257592436232690627 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G012082P06AtanDown * q11EdgeS003G012082P06AtanH0) + (((-q11EdgeS003G012082P06AtanDown) * q11EdgeS003G012082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G012082P06AtanUp - q11EdgeS003G012082P06AtanDown)) = N3.frac (-142918773415259219558898110047153238792966048512887292928141153052931771406315084729147363258218577033296630410586644965056014236155647257592436232690627) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G012082P06AtanSeries.lo = N3.frac (-142918773417354680978012281138834750795224747343953725560889074476539439641751547582197139357858223134774647801822191806065399850452255535183398273934397) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e90acbda8df65da3
  have hBridge53 : q11EdgeS003G012082P06AtanSeries.hi = N3.frac (-142918773415259219558898110047153238792966048512887292928141153052931771406315084729147363258218577033296630410586644965056014236155647257592436232690627) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_510806d35795d68c
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-142918773417354680978012281138834750795224747343953725560889074476539439641751547582197139357858223134774647801822191806065399850452255535183398273934397 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-142918773417354680978012281138834750795224747343953725560889074476539439641751547582197139357858223134774647801822191806065399850452255535183398273934397 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G012082P06AtanDown * q11EdgeS003G012082P06AtanH0) - (((-q11EdgeS003G012082P06AtanDown) * q11EdgeS003G012082P06AtanP6) / (13 : Rat))) = q11EdgeS003G012082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-142918773415259219558898110047153238792966048512887292928141153052931771406315084729147363258218577033296630410586644965056014236155647257592436232690627 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-142918773415259219558898110047153238792966048512887292928141153052931771406315084729147363258218577033296630410586644965056014236155647257592436232690627 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G012082P06AtanDown * q11EdgeS003G012082P06AtanH0) + (((-q11EdgeS003G012082P06AtanDown) * q11EdgeS003G012082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G012082P06AtanUp - q11EdgeS003G012082P06AtanDown)) = q11EdgeS003G012082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_cbd4da1bb31ab8f6 : q11EdgeS003G012082P06AtanShifted.lo = N3.frac (40196289070567935957289438698040391525818584076014498782547358849408610271492133819087719264365929447598777328192759334291545963271962019030441699772211157813716996691) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G012082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_43cf977e6b3ef842 : q11EdgeS003G012082P06AtanShifted.hi = N3.frac (40196289070767774731371811348146613245223706154933090067476670501948147334662333424831256160021076405747296897316617105661843724068560835787408340247335420176695405997) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G012082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P06AtanShifted_exact : atanS q11EdgeS003G012082P06AtanReduced = q11EdgeS003G012082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G012082P06AtanReduced q11EdgeS003G012082P06AtanRatio q11EdgeS003G012082P06AtanIndex q11EdgeS003G012082P06AtanSeries q11EdgeS003G012082P06AtanShifted
    q11EdgeS003G012082P06AtanIndex_exact q11EdgeS003G012082P06AtanRatio_exact q11EdgeS003G012082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G012082P06AtanSeries.lo = N3.frac (-142918773417354680978012281138834750795224747343953725560889074476539439641751547582197139357858223134774647801822191806065399850452255535183398273934397) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e90acbda8df65da3
  have hBridge9 : q11EdgeS003G012082P06AtanSeries.hi = N3.frac (-142918773415259219558898110047153238792966048512887292928141153052931771406315084729147363258218577033296630410586644965056014236155647257592436232690627) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_510806d35795d68c
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-142918773417354680978012281138834750795224747343953725560889074476539439641751547582197139357858223134774647801822191806065399850452255535183398273934397 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (40196289070567935957289438698040391525818584076014498782547358849408610271492133819087719264365929447598777328192759334291545963271962019030441699772211157813716996691 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G012082P06AtanSeries.lo) = N3.frac (40196289070567935957289438698040391525818584076014498782547358849408610271492133819087719264365929447598777328192759334291545963271962019030441699772211157813716996691) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-142918773415259219558898110047153238792966048512887292928141153052931771406315084729147363258218577033296630410586644965056014236155647257592436232690627 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (40196289070767774731371811348146613245223706154933090067476670501948147334662333424831256160021076405747296897316617105661843724068560835787408340247335420176695405997 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G012082P06AtanSeries.hi) = N3.frac (40196289070767774731371811348146613245223706154933090067476670501948147334662333424831256160021076405747296897316617105661843724068560835787408340247335420176695405997) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G012082P06AtanShifted.lo = N3.frac (40196289070567935957289438698040391525818584076014498782547358849408610271492133819087719264365929447598777328192759334291545963271962019030441699772211157813716996691) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cbd4da1bb31ab8f6
  have hBridge21 : q11EdgeS003G012082P06AtanShifted.hi = N3.frac (40196289070767774731371811348146613245223706154933090067476670501948147334662333424831256160021076405747296897316617105661843724068560835787408340247335420176695405997) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_43cf977e6b3ef842
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (40196289070567935957289438698040391525818584076014498782547358849408610271492133819087719264365929447598777328192759334291545963271962019030441699772211157813716996691 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (40196289070567935957289438698040391525818584076014498782547358849408610271492133819087719264365929447598777328192759334291545963271962019030441699772211157813716996691 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G012082P06AtanSeries.lo) = q11EdgeS003G012082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (40196289070767774731371811348146613245223706154933090067476670501948147334662333424831256160021076405747296897316617105661843724068560835787408340247335420176695405997 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (40196289070767774731371811348146613245223706154933090067476670501948147334662333424831256160021076405747296897316617105661843724068560835787408340247335420176695405997 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G012082P06AtanSeries.hi) = q11EdgeS003G012082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G012082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_cd126e664adc3982 : q11EdgeS003G012082P06AtanPositive.lo = N3.frac (304935063152099489568810182909205119857119269192286713234331304174431669706864426029904946015892486242052505316558633329366071745633505576886538457281750218100312527443) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G012082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f050d3a995d0cb16 : q11EdgeS003G012082P06AtanPositive.hi = N3.frac (304935063152299328343991142773756528061388329140080563708654722103036391344178771926635395958228385874875393545155108255743357038557946279021047707635574018054086569389) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G012082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P06AtanPositive_exact : atanP q11EdgeS003G012082P06AtanMagnitude = q11EdgeS003G012082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G012082P06AtanMagnitude q11EdgeS003G012082P06AtanReduced q11EdgeS003G012082P06AtanShifted q11EdgeS003G012082P06AtanPositive
    q11EdgeS003G012082P06AtanReduced_exact q11EdgeS003G012082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082P06AtanMagnitude = N3.frac (6959277267468383711721) (1287564213350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1287564213350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1287564213349999999999 rfl
  have hInt7 : (1 : Int) * 1287564213350000000000 < (6959277267468383711721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5671713054118383711720 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G012082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G012082P06AtanShifted.lo = N3.frac (40196289070567935957289438698040391525818584076014498782547358849408610271492133819087719264365929447598777328192759334291545963271962019030441699772211157813716996691) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cbd4da1bb31ab8f6
  have hBridge24 : q11EdgeS003G012082P06AtanShifted.hi = N3.frac (40196289070767774731371811348146613245223706154933090067476670501948147334662333424831256160021076405747296897316617105661843724068560835787408340247335420176695405997) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_43cf977e6b3ef842
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (40196289070767774731371811348146613245223706154933090067476670501948147334662333424831256160021076405747296897316617105661843724068560835787408340247335420176695405997 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (304935063152099489568810182909205119857119269192286713234331304174431669706864426029904946015892486242052505316558633329366071745633505576886538457281750218100312527443 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G012082P06AtanShifted.hi) = N3.frac (304935063152099489568810182909205119857119269192286713234331304174431669706864426029904946015892486242052505316558633329366071745633505576886538457281750218100312527443) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (40196289070567935957289438698040391525818584076014498782547358849408610271492133819087719264365929447598777328192759334291545963271962019030441699772211157813716996691 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (304935063152299328343991142773756528061388329140080563708654722103036391344178771926635395958228385874875393545155108255743357038557946279021047707635574018054086569389 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G012082P06AtanShifted.lo) = N3.frac (304935063152299328343991142773756528061388329140080563708654722103036391344178771926635395958228385874875393545155108255743357038557946279021047707635574018054086569389) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G012082P06AtanPositive.lo = N3.frac (304935063152099489568810182909205119857119269192286713234331304174431669706864426029904946015892486242052505316558633329366071745633505576886538457281750218100312527443) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cd126e664adc3982
  have hBridge46 : q11EdgeS003G012082P06AtanPositive.hi = N3.frac (304935063152299328343991142773756528061388329140080563708654722103036391344178771926635395958228385874875393545155108255743357038557946279021047707635574018054086569389) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f050d3a995d0cb16
  have hInt47 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (304935063152099489568810182909205119857119269192286713234331304174431669706864426029904946015892486242052505316558633329366071745633505576886538457281750218100312527443 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (304935063152099489568810182909205119857119269192286713234331304174431669706864426029904946015892486242052505316558633329366071745633505576886538457281750218100312527443 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G012082P06AtanShifted.hi) = q11EdgeS003G012082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (304935063152299328343991142773756528061388329140080563708654722103036391344178771926635395958228385874875393545155108255743357038557946279021047707635574018054086569389 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (304935063152299328343991142773756528061388329140080563708654722103036391344178771926635395958228385874875393545155108255743357038557946279021047707635574018054086569389 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G012082P06AtanShifted.lo) = q11EdgeS003G012082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G012082P06AtanValue_exact : atanI q11EdgeS003G012082P06AtanArgument = q11EdgeS003G012082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G012082P06AtanArgument q11EdgeS003G012082P06AtanMagnitude q11EdgeS003G012082P06AtanPositive q11EdgeS003G012082P06AtanValue
    q11EdgeS003G012082P06AtanMagnitude_exact q11EdgeS003G012082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082P06AtanArgument = N3.frac (6959277267468383711721) (1287564213350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1287564213350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1287564213349999999999 rfl
  have hInt7 : (0 : Int) * 1287564213350000000000 ≤ (6959277267468383711721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6959277267468383711721 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G012082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G012082P06AtanPositive.lo = N3.frac (304935063152099489568810182909205119857119269192286713234331304174431669706864426029904946015892486242052505316558633329366071745633505576886538457281750218100312527443) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cd126e664adc3982
  have hBridge10 : q11EdgeS003G012082P06AtanPositive.hi = N3.frac (304935063152299328343991142773756528061388329140080563708654722103036391344178771926635395958228385874875393545155108255743357038557946279021047707635574018054086569389) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f050d3a995d0cb16
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1525958263685 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (304935063152099489568810182909205119857119269192286713234331304174431669706864426029904946015892486242052505316558633329366071745633505576886538457281750218100312527443 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 78763437900583797942473247940192172428627483967010159497829444873153034084877972004173181965395550219325727130873554707562567595113497024778486881717645503177601056768 rfl
  have hInt13 : (304935063152099489568810182909205119857119269192286713234331304174431669706864426029904946015892486242052505316558633329366071745633505576886538457281750218100312527443 : Int) * 1099511627776 < ((1525958263685 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 140954004988453499030314325834859665450193771246026755330999813324229575251272562930700549929127880782071779294694822367945954380626410493380639646282354496822398943231 rfl
  have hBridge14 : (rdn q11EdgeS003G012082P06AtanPositive.lo) = N3.frac (1525958263685) 1099511627776 := root129_rdn_cert (1525958263685 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1525958263687 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (304935063152299328343991142773756528061388329140080563708654722103036391344178771926635395958228385874875393545155108255743357038557946279021047707635574018054086569389 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 78771052003525790604728988874055550021948343860064183625119826598634782659530849471929791117326673351747558861963888767350817397676213066081670586781535917718963748863 rfl
  have hInt17 : (304935063152299328343991142773756528061388329140080563708654722103036391344178771926635395958228385874875393545155108255743357038557946279021047707635574018054086569389 : Int) * 1099511627776 ≤ (1525958263687 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 140946390885511506368058584900996287856872911352972731203709431598747826676619685462943940777196757649649947563604488308157704578063694452077455941218464082281036251136 rfl
  have hBridge18 : (rup q11EdgeS003G012082P06AtanPositive.hi) = N3.frac (1525958263687) 1099511627776 := root129_rup_cert (1525958263687 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G012082P06AtanValue.lo = N3.frac (1525958263685) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G012082P06AtanValue.hi = N3.frac (1525958263687) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1525958263685 : Int) * 1099511627776 = (1525958263685 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G012082P06AtanPositive.lo) = q11EdgeS003G012082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1525958263687 : Int) * 1099511627776 = (1525958263687 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G012082P06AtanPositive.hi) = q11EdgeS003G012082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G012082P06 : EV := ⟨⟨((-617085526235 : Rat) / 1099511627776), ((-77135690779 : Rat) / 137438953472)⟩, ⟨((736453900445 : Rat) / 2199023255552), ((736453900447 : Rat) / 2199023255552)⟩, ⟨((1525958263685 : Rat) / 1099511627776), ((1525958263687 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G012082P06AtU_exact : edge q11EdgeS003G012082P06U q11EdgeS003G012082Y = q11EdgeS003G012082P06 := by
  refine q11Edge082_exact q11EdgeS003G012082P06U q11EdgeS003G012082Y q11EdgeS003G012082P06LogArgument q11EdgeS003G012082P06AtanArgument q11EdgeS003G012082P06LogValue q11EdgeS003G012082P06AtanValue q11EdgeS003G012082P06
    q11EdgeS003G012082P06LogArgument_exact q11EdgeS003G012082P06AtanArgument_exact q11EdgeS003G012082P06LogValue_exact q11EdgeS003G012082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082P06U = N3.frac (6959277267468383711721) (5063226162868732645000) := rfl
  have hBridge5 : q11EdgeS003G012082Y = N3.frac (257512842670000000) (1012645232573746529) := rfl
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
  have hInt17 : 0 < (5063226162868732645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5063226162868732644999 rfl
  have hInt18 : (0 : Int) * 5063226162868732645000 ≤ (6959277267468383711721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6959277267468383711721 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G012082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1012645232573746529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1012645232573746528 rfl
  have hInt22 : (0 : Int) * 1012645232573746529 ≤ (257512842670000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 257512842670000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G012082P06LogValue.lo = N3.frac (736453900445) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G012082P06LogValue.hi = N3.frac (736453900447) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (736453900445 : Int) * (2199023255552 : Int) = (736453900445 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P06LogValue.lo) = N3.frac (736453900445) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (736453900447 : Int) * (2199023255552 : Int) = (736453900447 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P06LogValue.hi) = N3.frac (736453900447) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G012082P06AtanValue.lo = N3.frac (1525958263685) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G012082P06AtanValue.hi = N3.frac (1525958263687) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((736453900445 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1462569355107 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1462569355107) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11134152080267661440636199895040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6959277267468383711721 : Int) * (-1462569355107 : Int) * (11134152080267661440636199895040000 : Int) = (-10178425665092039115763405967109147 : Int) * 5063226162868732645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G012082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P06LogValue.lo) - (1 : Rat))) = N3.frac (-10178425665092039115763405967109147) (11134152080267661440636199895040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1012645232573746529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8698556312709110500497031168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (257512842670000000 : Int) * (1525958263685 : Int) * (8698556312709110500497031168 : Int) = (3069951955291420151866796875 : Int) * 1012645232573746529 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G012082Y * q11EdgeS003G012082P06AtanValue.lo) = N3.frac (3069951955291420151866796875) (8698556312709110500497031168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11134152080267661440636199895040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8698556312709110500497031168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11134152080267661440636199895040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-10178425665092039115763405967109147 : Int) * 8698556312709110500497031168 + (3069951955291420151866796875 : Int) * 11134152080267661440636199895040000) * (11134152080267661440636199895040000 : Int) = (-6248887162319021321373905967109147 : Int) * 11134152080267661440636199895040000 * 8698556312709110500497031168 := rfl
  have hBridge57 : ((q11EdgeS003G012082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082P06AtanValue.lo)) = N3.frac (-6248887162319021321373905967109147) (11134152080267661440636199895040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((736453900447 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1462569355105 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1462569355105) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2226830416053532288127239979008000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6959277267468383711721 : Int) * (-1462569355105 : Int) * (2226830416053532288127239979008000 : Int) = (-2035685133015624112245693839937141 : Int) * 5063226162868732645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G012082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P06LogValue.hi) - (1 : Rat))) = N3.frac (-2035685133015624112245693839937141) (2226830416053532288127239979008000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1012645232573746529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8698556312709110500497031168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (257512842670000000 : Int) * (1525958263687 : Int) * (8698556312709110500497031168 : Int) = (3069951955295443790033515625 : Int) * 1012645232573746529 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G012082Y * q11EdgeS003G012082P06AtanValue.hi) = N3.frac (3069951955295443790033515625) (8698556312709110500497031168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2226830416053532288127239979008000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8698556312709110500497031168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2226830416053532288127239979008000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2035685133015624112245693839937141 : Int) * 8698556312709110500497031168 + (3069951955295443790033515625 : Int) * 2226830416053532288127239979008000) * (2226830416053532288127239979008000 : Int) = (-1249777432459990501997113839937141 : Int) * 2226830416053532288127239979008000 * 8698556312709110500497031168 := rfl
  have hBridge77 : ((q11EdgeS003G012082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082P06AtanValue.hi)) = N3.frac (-1249777432459990501997113839937141) (2226830416053532288127239979008000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11134152080267661440636199895040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-617085526235 : Int) * 11134152080267661440636199895040000 ≤ (-6248887162319021321373905967109147 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2553155676733854794072431345532928 rfl
  have hInt80 : (-6248887162319021321373905967109147 : Int) * 1099511627776 < ((-617085526235 : Int)+1) * 11134152080267661440636199895040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8580996403533806646563768549507071 rfl
  have hBridge81 : (rdn ((q11EdgeS003G012082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082P06AtanValue.lo))) = N3.frac (-617085526235) 1099511627776 := root129_rdn_cert (-617085526235 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2226830416053532288127239979008000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-617085526232 : Int)-1) * 2226830416053532288127239979008000 < (-1249777432459990501997113839937141 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250246273108443504763734887235583 rfl
  have hInt84 : (-1249777432459990501997113839937141 : Int) * 1099511627776 ≤ (-617085526232 : Int) * 2226830416053532288127239979008000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1976584142945088783363505091772416 rfl
  have hBridge85 : (rup ((q11EdgeS003G012082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082P06AtanValue.hi))) = N3.frac (-617085526232) 1099511627776 := root129_rup_cert (-617085526232 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G012082P06.g.lo = N3.frac (-617085526235) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-617085526235 : Int) * 1099511627776 = (-617085526235 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G012082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082P06AtanValue.lo))) = q11EdgeS003G012082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G012082P06.g.hi = N3.frac (-77135690779) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-617085526232 : Int) * 137438953472 = (-77135690779 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G012082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082P06AtanValue.hi))) = q11EdgeS003G012082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G012082P06.l.lo = N3.frac (736453900445) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (736453900445 : Int) * 2199023255552 = (736453900445 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P06LogValue.lo) = q11EdgeS003G012082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G012082P06.l.hi = N3.frac (736453900447) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (736453900447 : Int) * 2199023255552 = (736453900447 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P06LogValue.hi) = q11EdgeS003G012082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G012082P06.a.lo = N3.frac (1525958263685) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1525958263685 : Int) * 1099511627776 = (1525958263685 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G012082P06AtanValue.lo = q11EdgeS003G012082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G012082P06.a.hi = N3.frac (1525958263687) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1525958263687 : Int) * 1099511627776 = (1525958263687 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G012082P06AtanValue.hi = q11EdgeS003G012082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G012082P06_exact : edge (q11EdgeS003G012082X - pinnedEdge 6) q11EdgeS003G012082Y = q11EdgeS003G012082P06 := by
  rw [q11EdgeS003G012082P06U_exact]
  exact q11EdgeS003G012082P06AtU_exact

end Li2Lean.P0.Q11Data
end
