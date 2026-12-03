/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G027.Coordinates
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
def q11EdgeS003G027082P03U : Rat := ((54965697378995151 : Rat) / 32156930625651250)
def q11EdgeS003G027082P03LogArgument : Rat := ((3169853978796078166214068481512801 : Rat) / 1034068187262947292764486626562500)
def q11EdgeS003G027082P03AtanArgument : Rat := ((54965697378995151 : Rat) / 12191230062500000)
theorem q11EdgeS003G027082P03U_exact : q11EdgeS003G027082X - pinnedEdge 3 = q11EdgeS003G027082P03U := by
  have hBridge1 : q11EdgeS003G027082X = N3.frac (300255116080108729) (128627722502605000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32156930625651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((300255116080108729 : Int) * 32 - (20 : Int) * 128627722502605000) * (32156930625651250 : Int) = (54965697378995151 : Int) * 128627722502605000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G027082X - pinnedEdge 3) = N3.frac (54965697378995151) (32156930625651250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G027082P03U = N3.frac (54965697378995151) (32156930625651250) := rfl
  have hInt9 : (32156930625651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (32156930625651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (54965697378995151 : Int) * 32156930625651250 = (54965697378995151 : Int) * 32156930625651250 := rfl
  have hBridge12 : (q11EdgeS003G027082X - pinnedEdge 3) = q11EdgeS003G027082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G027082P03LogArgument_exact : q11EdgeS003G027082P03U ^ 2 + q11EdgeS003G027082Y ^ 2 = q11EdgeS003G027082P03LogArgument := by
  have hBridge1 : q11EdgeS003G027082P03U = N3.frac (54965697378995151) (32156930625651250) := rfl
  have hInt2 : (32156930625651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (32156930625651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1034068187262947292764486626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54965697378995151 : Int) * (54965697378995151 : Int) * (1034068187262947292764486626562500 : Int) = (3021227888359274412307818481512801 : Int) * 32156930625651250 * 32156930625651250 := rfl
  have hBridge6 : (q11EdgeS003G027082P03U * q11EdgeS003G027082P03U) = N3.frac (3021227888359274412307818481512801) (1034068187262947292764486626562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P03U ^ 2) = (q11EdgeS003G027082P03U * q11EdgeS003G027082P03U) := pow_two q11EdgeS003G027082P03U
  have hBridge8 : (q11EdgeS003G027082P03U ^ 2) = N3.frac (3021227888359274412307818481512801) (1034068187262947292764486626562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082Y = N3.frac (9752984050000) (25725544500521) := rfl
  have hInt10 : (25725544500521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (25725544500521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (661803639848286267369271441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9752984050000 : Int) * (9752984050000 : Int) * (661803639848286267369271441 : Int) = (95120697879554402500000000 : Int) * 25725544500521 * 25725544500521 := rfl
  have hBridge14 : (q11EdgeS003G027082Y * q11EdgeS003G027082Y) = N3.frac (95120697879554402500000000) (661803639848286267369271441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G027082Y ^ 2) = (q11EdgeS003G027082Y * q11EdgeS003G027082Y) := pow_two q11EdgeS003G027082Y
  have hBridge16 : (q11EdgeS003G027082Y ^ 2) = N3.frac (95120697879554402500000000) (661803639848286267369271441) := hBridge15.trans hBridge14
  have hInt17 : (1034068187262947292764486626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (661803639848286267369271441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1034068187262947292764486626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((3021227888359274412307818481512801 : Int) * 661803639848286267369271441 + (95120697879554402500000000 : Int) * 1034068187262947292764486626562500) * (1034068187262947292764486626562500 : Int) = (3169853978796078166214068481512801 : Int) * 1034068187262947292764486626562500 * 661803639848286267369271441 := rfl
  have hBridge21 : ((q11EdgeS003G027082P03U ^ 2) + (q11EdgeS003G027082Y ^ 2)) = N3.frac (3169853978796078166214068481512801) (1034068187262947292764486626562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G027082P03LogArgument = N3.frac (3169853978796078166214068481512801) (1034068187262947292764486626562500) := rfl
  have hInt23 : (1034068187262947292764486626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1034068187262947292764486626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3169853978796078166214068481512801 : Int) * 1034068187262947292764486626562500 = (3169853978796078166214068481512801 : Int) * 1034068187262947292764486626562500 := rfl
  have hBridge26 : ((q11EdgeS003G027082P03U ^ 2) + (q11EdgeS003G027082Y ^ 2)) = q11EdgeS003G027082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G027082P03AtanArgument_exact : q11EdgeS003G027082P03U / q11EdgeS003G027082Y = q11EdgeS003G027082P03AtanArgument := by
  have hBridge1 : q11EdgeS003G027082P03U = N3.frac (54965697378995151) (32156930625651250) := rfl
  have hBridge2 : q11EdgeS003G027082Y = N3.frac (9752984050000) (25725544500521) := rfl
  have hInt3 : (32156930625651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25725544500521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12191230062500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (9752984050000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (54965697378995151 : Int) * 25725544500521 * (12191230062500000 : Int) = (54965697378995151 : Int) * 32156930625651250 * (9752984050000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G027082P03U / q11EdgeS003G027082Y) = N3.frac (54965697378995151) (12191230062500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G027082P03AtanArgument = N3.frac (54965697378995151) (12191230062500000) := rfl
  have hInt10 : (12191230062500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (12191230062500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (54965697378995151 : Int) * 12191230062500000 = (54965697378995151 : Int) * 12191230062500000 := rfl
  have hBridge13 : (q11EdgeS003G027082P03U / q11EdgeS003G027082Y) = q11EdgeS003G027082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G027082P03LogK : Int := 2
def q11EdgeS003G027082P03LogDown : Rat := ((210654103313 : Rat) / 274877906944)
def q11EdgeS003G027082P03LogUp : Rat := ((842616413253 : Rat) / 1099511627776)
def q11EdgeS003G027082P03LogY : Rat := ((-64223803631 : Rat) / 485532010257)
theorem q11EdgeS003G027082P03LogK_exact : logRed q11EdgeS003G027082P03LogArgument = q11EdgeS003G027082P03LogK := by
  have hBridge1 : q11EdgeS003G027082P03LogArgument = N3.frac (3169853978796078166214068481512801) (1034068187262947292764486626562500) := rfl
  have hInt2 : (1034068187262947292764486626562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-336406467149598714103963919672799 : Int) * 3169853978796078166214068481512801 + (1031227332512192654050110942907168 : Int) * 1034068187262947292764486626562500 = 1 := rfl
  have hBridge4 : q11EdgeS003G027082P03LogArgument.num = (3169853978796078166214068481512801 : Int) ∧ q11EdgeS003G027082P03LogArgument.den = (1034068187262947292764486626562500 : Nat) := N3.canonical hInt2 (-336406467149598714103963919672799) (1031227332512192654050110942907168) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 111 ≤ 3169853978796078166214068481512801 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3169853978796078166214068481512801 : Nat) < 2 ^ (111 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3169853978796078166214068481512801 = 111 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 109 ≤ 1034068187262947292764486626562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1034068187262947292764486626562500 : Nat) < 2 ^ (109 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1034068187262947292764486626562500 = 109 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1034068187262947292764486626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4136272749051789171057946506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3169853978796078166214068481512801 : Int) * 1 * (4136272749051789171057946506250000 : Int) = (3169853978796078166214068481512801 : Int) * 1034068187262947292764486626562500 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G027082P03LogArgument / pow2z (2 : Int)) = N3.frac (3169853978796078166214068481512801) (4136272749051789171057946506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (4136272749051789171057946506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4136272749051789171057946506249999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3169853978796078166214068481512801 : Int) * 3 ≤ (4 : Int) * 4136272749051789171057946506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7035529059818922185589580580461597 rfl
  have hBridge42 : (q11EdgeS003G027082P03LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (4136272749051789171057946506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4136272749051789171057946506249999 rfl
  have hInt45 : (2 : Int) * 4136272749051789171057946506250000 ≤ (3169853978796078166214068481512801 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1237016438284656156526312432038403 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G027082P03LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (111 : Int) - 109 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G027082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G027082P03LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3169853978796078166214068481512801 : Int) - (Nat.log2 1034068187262947292764486626562500 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G027082P03LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G027082P03LogDown_exact : rdn (q11EdgeS003G027082P03LogArgument / pow2z q11EdgeS003G027082P03LogK) = q11EdgeS003G027082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G027082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G027082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G027082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P03LogArgument = N3.frac (3169853978796078166214068481512801) (1034068187262947292764486626562500) := rfl
  have hInt10 : (1034068187262947292764486626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4136272749051789171057946506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3169853978796078166214068481512801 : Int) * 1 * (4136272749051789171057946506250000 : Int) = (3169853978796078166214068481512801 : Int) * 1034068187262947292764486626562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082P03LogArgument / pow2z q11EdgeS003G027082P03LogK) = N3.frac (3169853978796078166214068481512801) (4136272749051789171057946506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4136272749051789171057946506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (842616413252 : Int) * 4136272749051789171057946506250000 ≤ (3169853978796078166214068481512801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 297617988822352030816789666160576 rfl
  have hInt18 : (3169853978796078166214068481512801 : Int) * 1099511627776 < ((842616413252 : Int)+1) * 4136272749051789171057946506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3838654760229437140241156840089423 rfl
  have hBridge19 : (rdn (q11EdgeS003G027082P03LogArgument / pow2z q11EdgeS003G027082P03LogK)) = N3.frac (842616413252) 1099511627776 := root129_rdn_cert (842616413252 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G027082P03LogDown = N3.frac (210654103313) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (842616413252 : Int) * 274877906944 = (210654103313 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G027082P03LogArgument / pow2z q11EdgeS003G027082P03LogK)) = q11EdgeS003G027082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G027082P03LogUp_exact : rup (q11EdgeS003G027082P03LogArgument / pow2z q11EdgeS003G027082P03LogK) = q11EdgeS003G027082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G027082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G027082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G027082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P03LogArgument = N3.frac (3169853978796078166214068481512801) (1034068187262947292764486626562500) := rfl
  have hInt10 : (1034068187262947292764486626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4136272749051789171057946506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3169853978796078166214068481512801 : Int) * 1 * (4136272749051789171057946506250000 : Int) = (3169853978796078166214068481512801 : Int) * 1034068187262947292764486626562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082P03LogArgument / pow2z q11EdgeS003G027082P03LogK) = N3.frac (3169853978796078166214068481512801) (4136272749051789171057946506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4136272749051789171057946506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((842616413253 : Int)-1) * 4136272749051789171057946506250000 < (3169853978796078166214068481512801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 297617988822352030816789666160575 rfl
  have hInt18 : (3169853978796078166214068481512801 : Int) * 1099511627776 ≤ (842616413253 : Int) * 4136272749051789171057946506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3838654760229437140241156840089424 rfl
  have hBridge19 : (rup (q11EdgeS003G027082P03LogArgument / pow2z q11EdgeS003G027082P03LogK)) = N3.frac (842616413253) 1099511627776 := root129_rup_cert (842616413253 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G027082P03LogUp = N3.frac (842616413253) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (842616413253 : Int) * 1099511627776 = (842616413253 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G027082P03LogArgument / pow2z q11EdgeS003G027082P03LogK)) = q11EdgeS003G027082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G027082P03LogY_exact : logCoordinate q11EdgeS003G027082P03LogDown = q11EdgeS003G027082P03LogY := by
  have hBridge1 : q11EdgeS003G027082P03LogDown = N3.frac (210654103313) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((210654103313 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-64223803631 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS003G027082P03LogDown - (1 : Rat)) = N3.frac (-64223803631) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((210654103313 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (485532010257 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS003G027082P03LogDown + (1 : Rat)) = N3.frac (485532010257) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (485532010257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (485532010257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-64223803631 : Int) * 274877906944 * (485532010257 : Int) = (-64223803631 : Int) * 274877906944 * (485532010257 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G027082P03LogDown - (1 : Rat)) / (q11EdgeS003G027082P03LogDown + (1 : Rat))) = N3.frac (-64223803631) (485532010257) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G027082P03LogDown = ((q11EdgeS003G027082P03LogDown - (1 : Rat)) / (q11EdgeS003G027082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G027082P03LogDown = N3.frac (-64223803631) (485532010257) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G027082P03LogY = N3.frac (-64223803631) (485532010257) := rfl
  have hInt23 : (485532010257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (485532010257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-64223803631 : Int) * 485532010257 = (-64223803631 : Int) * 485532010257 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G027082P03LogDown = q11EdgeS003G027082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G027082P03LogH0 : Rat := ((4475599071149130424928852883060389411557001368261017821529030727204108127343545938499198689853996588746263866133381236 : Rat) / 4449373404196934668511408087302291633163970727483403304752107998047053456011220570174879520099311978649539739865309855)
def q11EdgeS003G027082P03LogH1 : Rat := ((6358204554684043173993497388425850423351216460145571571781766461227066819933264117403569364021 : Rat) / 18873963881824135756293513141420158515425445892967092882718333711606756329929211176725043304895)
def q11EdgeS003G027082P03LogH2 : Rat := ((16215315090414719267465533955407977362539450590038015031391114413473696 : Rat) / 80062175109058340845182806035302523055913620063470417576204743435717855)
def q11EdgeS003G027082P03LogH3 : Rat := ((9837332096055835201482225966037492545486942025 : Rat) / 67923748538762279964179325928603263677016899379)
def q11EdgeS003G027082P03LogH4 : Rat := ((32472554758046152152148 : Rat) / 288128295869582120585171)
def q11EdgeS003G027082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G027082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G027082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G027082P03LogP1 : Rat := ((4124696952833248784161 : Rat) / 235741332984203553206049)
def q11EdgeS003G027082P03LogP2 : Rat := ((17013124952711887745267468690849784764473921 : Rat) / 55573976077169138152510357577948124826650190401)
def q11EdgeS003G027082P03LogP3 : Rat := ((70173984650622033198697231617378771476278337373075228420042365281 : Rat) / 13101083199664092138302640987594958318240410555840613785197139834935649)
def q11EdgeS003G027082P03LogP4 : Rat := ((289446420656587872628572767158212494912047267356771873200190020523998977386503889114241 : Rat) / 3088466817025767669211665786777844120705982055212797017172090970990196490352052738009552540801)
def q11EdgeS003G027082P03LogP5 : Rat := ((1193878769290718715043093520990300568915332784257947826104546931030056819633017301394567531468371276480336801 : Rat) / 728079284323134763938230414285829539972286119042738722595799490589517838256381547846798466925341960142651957432505249)
def q11EdgeS003G027082P03LogP6 : Rat := ((4924388121745736718774726788331146675254323563017078613142088706463216371481678989931396187004655773829221964172306766857034208961 : Rat) / 171638381004520726312850446807973525725497802214506202168906261688598912994255353794915607897885770614679202681428316389161384933959971051201)
theorem q11EdgeS003G027082P03LogH6_exact : hsum (q11EdgeS003G027082P03LogY ^ 2) 6 0 = q11EdgeS003G027082P03LogH6 := by
  have hBridge1 : q11EdgeS003G027082P03LogY = N3.frac (-64223803631) (485532010257) := rfl
  have hInt2 : (485532010257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (485532010257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (235741332984203553206049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-64223803631 : Int) * (-64223803631 : Int) * (235741332984203553206049 : Int) = (4124696952833248784161 : Int) * 485532010257 * 485532010257 := rfl
  have hBridge6 : (q11EdgeS003G027082P03LogY * q11EdgeS003G027082P03LogY) = N3.frac (4124696952833248784161) (235741332984203553206049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P03LogY ^ 2) = (q11EdgeS003G027082P03LogY * q11EdgeS003G027082P03LogY) := pow_two q11EdgeS003G027082P03LogY
  have hBridge8 : (q11EdgeS003G027082P03LogY ^ 2) = N3.frac (4124696952833248784161) (235741332984203553206049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G027082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G027082P03LogH5_exact : hsum (q11EdgeS003G027082P03LogY ^ 2) 5 1 = q11EdgeS003G027082P03LogH5 := by
  have hBridge1 : q11EdgeS003G027082P03LogY = N3.frac (-64223803631) (485532010257) := rfl
  have hInt2 : (485532010257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (485532010257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (235741332984203553206049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-64223803631 : Int) * (-64223803631 : Int) * (235741332984203553206049 : Int) = (4124696952833248784161 : Int) * 485532010257 * 485532010257 := rfl
  have hBridge6 : (q11EdgeS003G027082P03LogY * q11EdgeS003G027082P03LogY) = N3.frac (4124696952833248784161) (235741332984203553206049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P03LogY ^ 2) = (q11EdgeS003G027082P03LogY * q11EdgeS003G027082P03LogY) := pow_two q11EdgeS003G027082P03LogY
  have hBridge8 : (q11EdgeS003G027082P03LogY ^ 2) = N3.frac (4124696952833248784161) (235741332984203553206049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (235741332984203553206049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4124696952833248784161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 235741332984203553206049 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G027082P03LogY ^ 2) * q11EdgeS003G027082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G027082P03LogY ^ 2) * q11EdgeS003G027082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G027082P03LogY ^ 2) * q11EdgeS003G027082P03LogH6)) = q11EdgeS003G027082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082P03LogY ^ 2) 5 0 q11EdgeS003G027082P03LogH6 q11EdgeS003G027082P03LogH5 q11EdgeS003G027082P03LogH6_exact hBridge32
theorem q11EdgeS003G027082P03LogH4_exact : hsum (q11EdgeS003G027082P03LogY ^ 2) 4 2 = q11EdgeS003G027082P03LogH4 := by
  have hBridge1 : q11EdgeS003G027082P03LogY = N3.frac (-64223803631) (485532010257) := rfl
  have hInt2 : (485532010257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (485532010257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (235741332984203553206049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-64223803631 : Int) * (-64223803631 : Int) * (235741332984203553206049 : Int) = (4124696952833248784161 : Int) * 485532010257 * 485532010257 := rfl
  have hBridge6 : (q11EdgeS003G027082P03LogY * q11EdgeS003G027082P03LogY) = N3.frac (4124696952833248784161) (235741332984203553206049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P03LogY ^ 2) = (q11EdgeS003G027082P03LogY * q11EdgeS003G027082P03LogY) := pow_two q11EdgeS003G027082P03LogY
  have hBridge8 : (q11EdgeS003G027082P03LogY ^ 2) = N3.frac (4124696952833248784161) (235741332984203553206049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P03LogH4 = N3.frac (32472554758046152152148) (288128295869582120585171) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (235741332984203553206049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2593154662826239085266539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4124696952833248784161 : Int) * (1 : Int) * (2593154662826239085266539 : Int) = (4124696952833248784161 : Int) * 235741332984203553206049 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G027082P03LogY ^ 2) * q11EdgeS003G027082P03LogH5) = N3.frac (4124696952833248784161) (2593154662826239085266539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2593154662826239085266539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (288128295869582120585171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2593154662826239085266539 + (4124696952833248784161 : Int) * 9) * (288128295869582120585171 : Int) = (32472554758046152152148 : Int) * 9 * 2593154662826239085266539 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G027082P03LogY ^ 2) * q11EdgeS003G027082P03LogH5)) = N3.frac (32472554758046152152148) (288128295869582120585171) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (288128295869582120585171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (288128295869582120585171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (32472554758046152152148 : Int) * 288128295869582120585171 = (32472554758046152152148 : Int) * 288128295869582120585171 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G027082P03LogY ^ 2) * q11EdgeS003G027082P03LogH5)) = q11EdgeS003G027082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082P03LogY ^ 2) 4 1 q11EdgeS003G027082P03LogH5 q11EdgeS003G027082P03LogH4 q11EdgeS003G027082P03LogH5_exact hBridge32
theorem q11EdgeS003G027082P03LogH3_exact : hsum (q11EdgeS003G027082P03LogY ^ 2) 3 3 = q11EdgeS003G027082P03LogH3 := by
  have hBridge1 : q11EdgeS003G027082P03LogY = N3.frac (-64223803631) (485532010257) := rfl
  have hInt2 : (485532010257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (485532010257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (235741332984203553206049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-64223803631 : Int) * (-64223803631 : Int) * (235741332984203553206049 : Int) = (4124696952833248784161 : Int) * 485532010257 * 485532010257 := rfl
  have hBridge6 : (q11EdgeS003G027082P03LogY * q11EdgeS003G027082P03LogY) = N3.frac (4124696952833248784161) (235741332984203553206049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P03LogY ^ 2) = (q11EdgeS003G027082P03LogY * q11EdgeS003G027082P03LogY) := pow_two q11EdgeS003G027082P03LogY
  have hBridge8 : (q11EdgeS003G027082P03LogY ^ 2) = N3.frac (4124696952833248784161) (235741332984203553206049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P03LogH3 = N3.frac (9837332096055835201482225966037492545486942025) (67923748538762279964179325928603263677016899379) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082P03LogH4 = N3.frac (32472554758046152152148) (288128295869582120585171) := rfl
  have hInt19 : (235741332984203553206049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (288128295869582120585171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (67923748538762279964179325928603263677016899379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4124696952833248784161 : Int) * (32472554758046152152148 : Int) * (67923748538762279964179325928603263677016899379 : Int) = (133939447661223778028036547665597734484527828 : Int) * 235741332984203553206049 * 288128295869582120585171 := rfl
  have hBridge23 : ((q11EdgeS003G027082P03LogY ^ 2) * q11EdgeS003G027082P03LogH4) = N3.frac (133939447661223778028036547665597734484527828) (67923748538762279964179325928603263677016899379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (67923748538762279964179325928603263677016899379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (67923748538762279964179325928603263677016899379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 67923748538762279964179325928603263677016899379 + (133939447661223778028036547665597734484527828 : Int) * 7) * (67923748538762279964179325928603263677016899379 : Int) = (9837332096055835201482225966037492545486942025 : Int) * 7 * 67923748538762279964179325928603263677016899379 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G027082P03LogY ^ 2) * q11EdgeS003G027082P03LogH4)) = N3.frac (9837332096055835201482225966037492545486942025) (67923748538762279964179325928603263677016899379) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (67923748538762279964179325928603263677016899379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (67923748538762279964179325928603263677016899379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9837332096055835201482225966037492545486942025 : Int) * 67923748538762279964179325928603263677016899379 = (9837332096055835201482225966037492545486942025 : Int) * 67923748538762279964179325928603263677016899379 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G027082P03LogY ^ 2) * q11EdgeS003G027082P03LogH4)) = q11EdgeS003G027082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082P03LogY ^ 2) 3 2 q11EdgeS003G027082P03LogH4 q11EdgeS003G027082P03LogH3 q11EdgeS003G027082P03LogH4_exact hBridge32
theorem q11EdgeS003G027082P03LogH2_exact : hsum (q11EdgeS003G027082P03LogY ^ 2) 2 4 = q11EdgeS003G027082P03LogH2 := by
  have hBridge1 : q11EdgeS003G027082P03LogY = N3.frac (-64223803631) (485532010257) := rfl
  have hInt2 : (485532010257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (485532010257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (235741332984203553206049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-64223803631 : Int) * (-64223803631 : Int) * (235741332984203553206049 : Int) = (4124696952833248784161 : Int) * 485532010257 * 485532010257 := rfl
  have hBridge6 : (q11EdgeS003G027082P03LogY * q11EdgeS003G027082P03LogY) = N3.frac (4124696952833248784161) (235741332984203553206049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P03LogY ^ 2) = (q11EdgeS003G027082P03LogY * q11EdgeS003G027082P03LogY) := pow_two q11EdgeS003G027082P03LogY
  have hBridge8 : (q11EdgeS003G027082P03LogY ^ 2) = N3.frac (4124696952833248784161) (235741332984203553206049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P03LogH2 = N3.frac (16215315090414719267465533955407977362539450590038015031391114413473696) (80062175109058340845182806035302523055913620063470417576204743435717855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082P03LogH3 = N3.frac (9837332096055835201482225966037492545486942025) (67923748538762279964179325928603263677016899379) := rfl
  have hInt19 : (235741332984203553206049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (67923748538762279964179325928603263677016899379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16012435021811668169036561207060504611182724012694083515240948687143571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4124696952833248784161 : Int) * (9837332096055835201482225966037492545486942025 : Int) * (16012435021811668169036561207060504611182724012694083515240948687143571 : Int) = (40576013720610219685794549669494550271345315468786303230033145266025 : Int) * 235741332984203553206049 * 67923748538762279964179325928603263677016899379 := rfl
  have hBridge23 : ((q11EdgeS003G027082P03LogY ^ 2) * q11EdgeS003G027082P03LogH3) = N3.frac (40576013720610219685794549669494550271345315468786303230033145266025) (16012435021811668169036561207060504611182724012694083515240948687143571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16012435021811668169036561207060504611182724012694083515240948687143571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (80062175109058340845182806035302523055913620063470417576204743435717855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16012435021811668169036561207060504611182724012694083515240948687143571 + (40576013720610219685794549669494550271345315468786303230033145266025 : Int) * 5) * (80062175109058340845182806035302523055913620063470417576204743435717855 : Int) = (16215315090414719267465533955407977362539450590038015031391114413473696 : Int) * 5 * 16012435021811668169036561207060504611182724012694083515240948687143571 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G027082P03LogY ^ 2) * q11EdgeS003G027082P03LogH3)) = N3.frac (16215315090414719267465533955407977362539450590038015031391114413473696) (80062175109058340845182806035302523055913620063470417576204743435717855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (80062175109058340845182806035302523055913620063470417576204743435717855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (80062175109058340845182806035302523055913620063470417576204743435717855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16215315090414719267465533955407977362539450590038015031391114413473696 : Int) * 80062175109058340845182806035302523055913620063470417576204743435717855 = (16215315090414719267465533955407977362539450590038015031391114413473696 : Int) * 80062175109058340845182806035302523055913620063470417576204743435717855 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G027082P03LogY ^ 2) * q11EdgeS003G027082P03LogH3)) = q11EdgeS003G027082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082P03LogY ^ 2) 2 3 q11EdgeS003G027082P03LogH3 q11EdgeS003G027082P03LogH2 q11EdgeS003G027082P03LogH3_exact hBridge32
theorem q11EdgeS003G027082P03LogH1_exact : hsum (q11EdgeS003G027082P03LogY ^ 2) 1 5 = q11EdgeS003G027082P03LogH1 := by
  have hBridge1 : q11EdgeS003G027082P03LogY = N3.frac (-64223803631) (485532010257) := rfl
  have hInt2 : (485532010257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (485532010257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (235741332984203553206049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-64223803631 : Int) * (-64223803631 : Int) * (235741332984203553206049 : Int) = (4124696952833248784161 : Int) * 485532010257 * 485532010257 := rfl
  have hBridge6 : (q11EdgeS003G027082P03LogY * q11EdgeS003G027082P03LogY) = N3.frac (4124696952833248784161) (235741332984203553206049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P03LogY ^ 2) = (q11EdgeS003G027082P03LogY * q11EdgeS003G027082P03LogY) := pow_two q11EdgeS003G027082P03LogY
  have hBridge8 : (q11EdgeS003G027082P03LogY ^ 2) = N3.frac (4124696952833248784161) (235741332984203553206049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P03LogH1 = N3.frac (6358204554684043173993497388425850423351216460145571571781766461227066819933264117403569364021) (18873963881824135756293513141420158515425445892967092882718333711606756329929211176725043304895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082P03LogH2 = N3.frac (16215315090414719267465533955407977362539450590038015031391114413473696) (80062175109058340845182806035302523055913620063470417576204743435717855) := rfl
  have hInt19 : (235741332984203553206049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (80062175109058340845182806035302523055913620063470417576204743435717855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18873963881824135756293513141420158515425445892967092882718333711606756329929211176725043304895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4124696952833248784161 : Int) * (16215315090414719267465533955407977362539450590038015031391114413473696 : Int) * (18873963881824135756293513141420158515425445892967092882718333711606756329929211176725043304895 : Int) = (66883260742664588562326341285797584876067829156540610875655224024814709956860391828554929056 : Int) * 235741332984203553206049 * 80062175109058340845182806035302523055913620063470417576204743435717855 := rfl
  have hBridge23 : ((q11EdgeS003G027082P03LogY ^ 2) * q11EdgeS003G027082P03LogH2) = N3.frac (66883260742664588562326341285797584876067829156540610875655224024814709956860391828554929056) (18873963881824135756293513141420158515425445892967092882718333711606756329929211176725043304895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18873963881824135756293513141420158515425445892967092882718333711606756329929211176725043304895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18873963881824135756293513141420158515425445892967092882718333711606756329929211176725043304895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18873963881824135756293513141420158515425445892967092882718333711606756329929211176725043304895 + (66883260742664588562326341285797584876067829156540610875655224024814709956860391828554929056 : Int) * 3) * (18873963881824135756293513141420158515425445892967092882718333711606756329929211176725043304895 : Int) = (6358204554684043173993497388425850423351216460145571571781766461227066819933264117403569364021 : Int) * 3 * 18873963881824135756293513141420158515425445892967092882718333711606756329929211176725043304895 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G027082P03LogY ^ 2) * q11EdgeS003G027082P03LogH2)) = N3.frac (6358204554684043173993497388425850423351216460145571571781766461227066819933264117403569364021) (18873963881824135756293513141420158515425445892967092882718333711606756329929211176725043304895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18873963881824135756293513141420158515425445892967092882718333711606756329929211176725043304895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18873963881824135756293513141420158515425445892967092882718333711606756329929211176725043304895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6358204554684043173993497388425850423351216460145571571781766461227066819933264117403569364021 : Int) * 18873963881824135756293513141420158515425445892967092882718333711606756329929211176725043304895 = (6358204554684043173993497388425850423351216460145571571781766461227066819933264117403569364021 : Int) * 18873963881824135756293513141420158515425445892967092882718333711606756329929211176725043304895 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G027082P03LogY ^ 2) * q11EdgeS003G027082P03LogH2)) = q11EdgeS003G027082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082P03LogY ^ 2) 1 4 q11EdgeS003G027082P03LogH2 q11EdgeS003G027082P03LogH1 q11EdgeS003G027082P03LogH2_exact hBridge32
theorem q11EdgeS003G027082P03LogH0_exact : hsum (q11EdgeS003G027082P03LogY ^ 2) 0 6 = q11EdgeS003G027082P03LogH0 := by
  have hBridge1 : q11EdgeS003G027082P03LogY = N3.frac (-64223803631) (485532010257) := rfl
  have hInt2 : (485532010257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (485532010257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (235741332984203553206049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-64223803631 : Int) * (-64223803631 : Int) * (235741332984203553206049 : Int) = (4124696952833248784161 : Int) * 485532010257 * 485532010257 := rfl
  have hBridge6 : (q11EdgeS003G027082P03LogY * q11EdgeS003G027082P03LogY) = N3.frac (4124696952833248784161) (235741332984203553206049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P03LogY ^ 2) = (q11EdgeS003G027082P03LogY * q11EdgeS003G027082P03LogY) := pow_two q11EdgeS003G027082P03LogY
  have hBridge8 : (q11EdgeS003G027082P03LogY ^ 2) = N3.frac (4124696952833248784161) (235741332984203553206049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082P03LogH0 = N3.frac (4475599071149130424928852883060389411557001368261017821529030727204108127343545938499198689853996588746263866133381236) (4449373404196934668511408087302291633163970727483403304752107998047053456011220570174879520099311978649539739865309855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082P03LogH1 = N3.frac (6358204554684043173993497388425850423351216460145571571781766461227066819933264117403569364021) (18873963881824135756293513141420158515425445892967092882718333711606756329929211176725043304895) := rfl
  have hInt19 : (235741332984203553206049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18873963881824135756293513141420158515425445892967092882718333711606756329929211176725043304895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4449373404196934668511408087302291633163970727483403304752107998047053456011220570174879520099311978649539739865309855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4124696952833248784161 : Int) * (6358204554684043173993497388425850423351216460145571571781766461227066819933264117403569364021 : Int) * (4449373404196934668511408087302291633163970727483403304752107998047053456011220570174879520099311978649539739865309855 : Int) = (26225666952195756417444795758097778393030640777614516776922729157054671332325368324319169754684610096724126268071381 : Int) * 235741332984203553206049 * 18873963881824135756293513141420158515425445892967092882718333711606756329929211176725043304895 := rfl
  have hBridge23 : ((q11EdgeS003G027082P03LogY ^ 2) * q11EdgeS003G027082P03LogH1) = N3.frac (26225666952195756417444795758097778393030640777614516776922729157054671332325368324319169754684610096724126268071381) (4449373404196934668511408087302291633163970727483403304752107998047053456011220570174879520099311978649539739865309855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4449373404196934668511408087302291633163970727483403304752107998047053456011220570174879520099311978649539739865309855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4449373404196934668511408087302291633163970727483403304752107998047053456011220570174879520099311978649539739865309855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4449373404196934668511408087302291633163970727483403304752107998047053456011220570174879520099311978649539739865309855 + (26225666952195756417444795758097778393030640777614516776922729157054671332325368324319169754684610096724126268071381 : Int) * 1) * (4449373404196934668511408087302291633163970727483403304752107998047053456011220570174879520099311978649539739865309855 : Int) = (4475599071149130424928852883060389411557001368261017821529030727204108127343545938499198689853996588746263866133381236 : Int) * 1 * 4449373404196934668511408087302291633163970727483403304752107998047053456011220570174879520099311978649539739865309855 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G027082P03LogY ^ 2) * q11EdgeS003G027082P03LogH1)) = N3.frac (4475599071149130424928852883060389411557001368261017821529030727204108127343545938499198689853996588746263866133381236) (4449373404196934668511408087302291633163970727483403304752107998047053456011220570174879520099311978649539739865309855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4449373404196934668511408087302291633163970727483403304752107998047053456011220570174879520099311978649539739865309855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4449373404196934668511408087302291633163970727483403304752107998047053456011220570174879520099311978649539739865309855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4475599071149130424928852883060389411557001368261017821529030727204108127343545938499198689853996588746263866133381236 : Int) * 4449373404196934668511408087302291633163970727483403304752107998047053456011220570174879520099311978649539739865309855 = (4475599071149130424928852883060389411557001368261017821529030727204108127343545938499198689853996588746263866133381236 : Int) * 4449373404196934668511408087302291633163970727483403304752107998047053456011220570174879520099311978649539739865309855 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G027082P03LogY ^ 2) * q11EdgeS003G027082P03LogH1)) = q11EdgeS003G027082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082P03LogY ^ 2) 0 5 q11EdgeS003G027082P03LogH1 q11EdgeS003G027082P03LogH0 q11EdgeS003G027082P03LogH1_exact hBridge32
theorem q11EdgeS003G027082P03LogP0_exact : (q11EdgeS003G027082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G027082P03LogP0 := by
  have hBridge1 : q11EdgeS003G027082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G027082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G027082P03LogP1_exact : (q11EdgeS003G027082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G027082P03LogP1 := by
  have hBridge1 : q11EdgeS003G027082P03LogP1 = N3.frac (4124696952833248784161) (235741332984203553206049) := rfl
  have hBridge2 : q11EdgeS003G027082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G027082P03LogY = N3.frac (-64223803631) (485532010257) := rfl
  have hInt4 : (485532010257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (485532010257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (235741332984203553206049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-64223803631 : Int) * (-64223803631 : Int) * (235741332984203553206049 : Int) = (4124696952833248784161 : Int) * 485532010257 * 485532010257 := rfl
  have hBridge8 : (q11EdgeS003G027082P03LogY * q11EdgeS003G027082P03LogY) = N3.frac (4124696952833248784161) (235741332984203553206049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P03LogY ^ 2) = (q11EdgeS003G027082P03LogY * q11EdgeS003G027082P03LogY) := pow_two q11EdgeS003G027082P03LogY
  have hBridge10 : (q11EdgeS003G027082P03LogY ^ 2) = N3.frac (4124696952833248784161) (235741332984203553206049) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (235741332984203553206049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (235741332984203553206049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (4124696952833248784161 : Int) * (235741332984203553206049 : Int) = (4124696952833248784161 : Int) * 1 * 235741332984203553206049 := rfl
  have hBridge15 : (q11EdgeS003G027082P03LogP0 * (q11EdgeS003G027082P03LogY ^ 2)) = N3.frac (4124696952833248784161) (235741332984203553206049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (235741332984203553206049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (235741332984203553206049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4124696952833248784161 : Int) * 235741332984203553206049 = (4124696952833248784161 : Int) * 235741332984203553206049 := rfl
  have hBridge19 : (q11EdgeS003G027082P03LogP0 * (q11EdgeS003G027082P03LogY ^ 2)) = q11EdgeS003G027082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P03LogY ^ 2) 0 q11EdgeS003G027082P03LogP0 q11EdgeS003G027082P03LogP1 q11EdgeS003G027082P03LogP0_exact hBridge19
theorem q11EdgeS003G027082P03LogP2_exact : (q11EdgeS003G027082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G027082P03LogP2 := by
  have hBridge1 : q11EdgeS003G027082P03LogP2 = N3.frac (17013124952711887745267468690849784764473921) (55573976077169138152510357577948124826650190401) := rfl
  have hBridge2 : q11EdgeS003G027082P03LogP1 = N3.frac (4124696952833248784161) (235741332984203553206049) := rfl
  have hBridge3 : q11EdgeS003G027082P03LogY = N3.frac (-64223803631) (485532010257) := rfl
  have hInt4 : (485532010257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (485532010257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (235741332984203553206049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-64223803631 : Int) * (-64223803631 : Int) * (235741332984203553206049 : Int) = (4124696952833248784161 : Int) * 485532010257 * 485532010257 := rfl
  have hBridge8 : (q11EdgeS003G027082P03LogY * q11EdgeS003G027082P03LogY) = N3.frac (4124696952833248784161) (235741332984203553206049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P03LogY ^ 2) = (q11EdgeS003G027082P03LogY * q11EdgeS003G027082P03LogY) := pow_two q11EdgeS003G027082P03LogY
  have hBridge10 : (q11EdgeS003G027082P03LogY ^ 2) = N3.frac (4124696952833248784161) (235741332984203553206049) := hBridge9.trans hBridge8
  have hInt11 : (235741332984203553206049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (235741332984203553206049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (55573976077169138152510357577948124826650190401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4124696952833248784161 : Int) * (4124696952833248784161 : Int) * (55573976077169138152510357577948124826650190401 : Int) = (17013124952711887745267468690849784764473921 : Int) * 235741332984203553206049 * 235741332984203553206049 := rfl
  have hBridge15 : (q11EdgeS003G027082P03LogP1 * (q11EdgeS003G027082P03LogY ^ 2)) = N3.frac (17013124952711887745267468690849784764473921) (55573976077169138152510357577948124826650190401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (55573976077169138152510357577948124826650190401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (55573976077169138152510357577948124826650190401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17013124952711887745267468690849784764473921 : Int) * 55573976077169138152510357577948124826650190401 = (17013124952711887745267468690849784764473921 : Int) * 55573976077169138152510357577948124826650190401 := rfl
  have hBridge19 : (q11EdgeS003G027082P03LogP1 * (q11EdgeS003G027082P03LogY ^ 2)) = q11EdgeS003G027082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P03LogY ^ 2) 1 q11EdgeS003G027082P03LogP1 q11EdgeS003G027082P03LogP2 q11EdgeS003G027082P03LogP1_exact hBridge19
theorem q11EdgeS003G027082P03LogP3_exact : (q11EdgeS003G027082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G027082P03LogP3 := by
  have hBridge1 : q11EdgeS003G027082P03LogP3 = N3.frac (70173984650622033198697231617378771476278337373075228420042365281) (13101083199664092138302640987594958318240410555840613785197139834935649) := rfl
  have hBridge2 : q11EdgeS003G027082P03LogP2 = N3.frac (17013124952711887745267468690849784764473921) (55573976077169138152510357577948124826650190401) := rfl
  have hBridge3 : q11EdgeS003G027082P03LogY = N3.frac (-64223803631) (485532010257) := rfl
  have hInt4 : (485532010257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (485532010257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (235741332984203553206049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-64223803631 : Int) * (-64223803631 : Int) * (235741332984203553206049 : Int) = (4124696952833248784161 : Int) * 485532010257 * 485532010257 := rfl
  have hBridge8 : (q11EdgeS003G027082P03LogY * q11EdgeS003G027082P03LogY) = N3.frac (4124696952833248784161) (235741332984203553206049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P03LogY ^ 2) = (q11EdgeS003G027082P03LogY * q11EdgeS003G027082P03LogY) := pow_two q11EdgeS003G027082P03LogY
  have hBridge10 : (q11EdgeS003G027082P03LogY ^ 2) = N3.frac (4124696952833248784161) (235741332984203553206049) := hBridge9.trans hBridge8
  have hInt11 : (55573976077169138152510357577948124826650190401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (235741332984203553206049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13101083199664092138302640987594958318240410555840613785197139834935649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17013124952711887745267468690849784764473921 : Int) * (4124696952833248784161 : Int) * (13101083199664092138302640987594958318240410555840613785197139834935649 : Int) = (70173984650622033198697231617378771476278337373075228420042365281 : Int) * 55573976077169138152510357577948124826650190401 * 235741332984203553206049 := rfl
  have hBridge15 : (q11EdgeS003G027082P03LogP2 * (q11EdgeS003G027082P03LogY ^ 2)) = N3.frac (70173984650622033198697231617378771476278337373075228420042365281) (13101083199664092138302640987594958318240410555840613785197139834935649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13101083199664092138302640987594958318240410555840613785197139834935649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13101083199664092138302640987594958318240410555840613785197139834935649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (70173984650622033198697231617378771476278337373075228420042365281 : Int) * 13101083199664092138302640987594958318240410555840613785197139834935649 = (70173984650622033198697231617378771476278337373075228420042365281 : Int) * 13101083199664092138302640987594958318240410555840613785197139834935649 := rfl
  have hBridge19 : (q11EdgeS003G027082P03LogP2 * (q11EdgeS003G027082P03LogY ^ 2)) = q11EdgeS003G027082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P03LogY ^ 2) 2 q11EdgeS003G027082P03LogP2 q11EdgeS003G027082P03LogP3 q11EdgeS003G027082P03LogP2_exact hBridge19
theorem q11EdgeS003G027082P03LogP4_exact : (q11EdgeS003G027082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G027082P03LogP4 := by
  have hBridge1 : q11EdgeS003G027082P03LogP4 = N3.frac (289446420656587872628572767158212494912047267356771873200190020523998977386503889114241) (3088466817025767669211665786777844120705982055212797017172090970990196490352052738009552540801) := rfl
  have hBridge2 : q11EdgeS003G027082P03LogP3 = N3.frac (70173984650622033198697231617378771476278337373075228420042365281) (13101083199664092138302640987594958318240410555840613785197139834935649) := rfl
  have hBridge3 : q11EdgeS003G027082P03LogY = N3.frac (-64223803631) (485532010257) := rfl
  have hInt4 : (485532010257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (485532010257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (235741332984203553206049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-64223803631 : Int) * (-64223803631 : Int) * (235741332984203553206049 : Int) = (4124696952833248784161 : Int) * 485532010257 * 485532010257 := rfl
  have hBridge8 : (q11EdgeS003G027082P03LogY * q11EdgeS003G027082P03LogY) = N3.frac (4124696952833248784161) (235741332984203553206049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P03LogY ^ 2) = (q11EdgeS003G027082P03LogY * q11EdgeS003G027082P03LogY) := pow_two q11EdgeS003G027082P03LogY
  have hBridge10 : (q11EdgeS003G027082P03LogY ^ 2) = N3.frac (4124696952833248784161) (235741332984203553206049) := hBridge9.trans hBridge8
  have hInt11 : (13101083199664092138302640987594958318240410555840613785197139834935649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (235741332984203553206049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3088466817025767669211665786777844120705982055212797017172090970990196490352052738009552540801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (70173984650622033198697231617378771476278337373075228420042365281 : Int) * (4124696952833248784161 : Int) * (3088466817025767669211665786777844120705982055212797017172090970990196490352052738009552540801 : Int) = (289446420656587872628572767158212494912047267356771873200190020523998977386503889114241 : Int) * 13101083199664092138302640987594958318240410555840613785197139834935649 * 235741332984203553206049 := rfl
  have hBridge15 : (q11EdgeS003G027082P03LogP3 * (q11EdgeS003G027082P03LogY ^ 2)) = N3.frac (289446420656587872628572767158212494912047267356771873200190020523998977386503889114241) (3088466817025767669211665786777844120705982055212797017172090970990196490352052738009552540801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3088466817025767669211665786777844120705982055212797017172090970990196490352052738009552540801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3088466817025767669211665786777844120705982055212797017172090970990196490352052738009552540801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (289446420656587872628572767158212494912047267356771873200190020523998977386503889114241 : Int) * 3088466817025767669211665786777844120705982055212797017172090970990196490352052738009552540801 = (289446420656587872628572767158212494912047267356771873200190020523998977386503889114241 : Int) * 3088466817025767669211665786777844120705982055212797017172090970990196490352052738009552540801 := rfl
  have hBridge19 : (q11EdgeS003G027082P03LogP3 * (q11EdgeS003G027082P03LogY ^ 2)) = q11EdgeS003G027082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P03LogY ^ 2) 3 q11EdgeS003G027082P03LogP3 q11EdgeS003G027082P03LogP4 q11EdgeS003G027082P03LogP3_exact hBridge19
theorem q11EdgeS003G027082P03LogP5_exact : (q11EdgeS003G027082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G027082P03LogP5 := by
  have hBridge1 : q11EdgeS003G027082P03LogP5 = N3.frac (1193878769290718715043093520990300568915332784257947826104546931030056819633017301394567531468371276480336801) (728079284323134763938230414285829539972286119042738722595799490589517838256381547846798466925341960142651957432505249) := rfl
  have hBridge2 : q11EdgeS003G027082P03LogP4 = N3.frac (289446420656587872628572767158212494912047267356771873200190020523998977386503889114241) (3088466817025767669211665786777844120705982055212797017172090970990196490352052738009552540801) := rfl
  have hBridge3 : q11EdgeS003G027082P03LogY = N3.frac (-64223803631) (485532010257) := rfl
  have hInt4 : (485532010257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (485532010257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (235741332984203553206049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-64223803631 : Int) * (-64223803631 : Int) * (235741332984203553206049 : Int) = (4124696952833248784161 : Int) * 485532010257 * 485532010257 := rfl
  have hBridge8 : (q11EdgeS003G027082P03LogY * q11EdgeS003G027082P03LogY) = N3.frac (4124696952833248784161) (235741332984203553206049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P03LogY ^ 2) = (q11EdgeS003G027082P03LogY * q11EdgeS003G027082P03LogY) := pow_two q11EdgeS003G027082P03LogY
  have hBridge10 : (q11EdgeS003G027082P03LogY ^ 2) = N3.frac (4124696952833248784161) (235741332984203553206049) := hBridge9.trans hBridge8
  have hInt11 : (3088466817025767669211665786777844120705982055212797017172090970990196490352052738009552540801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (235741332984203553206049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (728079284323134763938230414285829539972286119042738722595799490589517838256381547846798466925341960142651957432505249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (289446420656587872628572767158212494912047267356771873200190020523998977386503889114241 : Int) * (4124696952833248784161 : Int) * (728079284323134763938230414285829539972286119042738722595799490589517838256381547846798466925341960142651957432505249 : Int) = (1193878769290718715043093520990300568915332784257947826104546931030056819633017301394567531468371276480336801 : Int) * 3088466817025767669211665786777844120705982055212797017172090970990196490352052738009552540801 * 235741332984203553206049 := rfl
  have hBridge15 : (q11EdgeS003G027082P03LogP4 * (q11EdgeS003G027082P03LogY ^ 2)) = N3.frac (1193878769290718715043093520990300568915332784257947826104546931030056819633017301394567531468371276480336801) (728079284323134763938230414285829539972286119042738722595799490589517838256381547846798466925341960142651957432505249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (728079284323134763938230414285829539972286119042738722595799490589517838256381547846798466925341960142651957432505249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (728079284323134763938230414285829539972286119042738722595799490589517838256381547846798466925341960142651957432505249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1193878769290718715043093520990300568915332784257947826104546931030056819633017301394567531468371276480336801 : Int) * 728079284323134763938230414285829539972286119042738722595799490589517838256381547846798466925341960142651957432505249 = (1193878769290718715043093520990300568915332784257947826104546931030056819633017301394567531468371276480336801 : Int) * 728079284323134763938230414285829539972286119042738722595799490589517838256381547846798466925341960142651957432505249 := rfl
  have hBridge19 : (q11EdgeS003G027082P03LogP4 * (q11EdgeS003G027082P03LogY ^ 2)) = q11EdgeS003G027082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P03LogY ^ 2) 4 q11EdgeS003G027082P03LogP4 q11EdgeS003G027082P03LogP5 q11EdgeS003G027082P03LogP4_exact hBridge19
theorem q11EdgeS003G027082P03LogP6_exact : (q11EdgeS003G027082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G027082P03LogP6 := by
  have hBridge1 : q11EdgeS003G027082P03LogP6 = N3.frac (4924388121745736718774726788331146675254323563017078613142088706463216371481678989931396187004655773829221964172306766857034208961) (171638381004520726312850446807973525725497802214506202168906261688598912994255353794915607897885770614679202681428316389161384933959971051201) := rfl
  have hBridge2 : q11EdgeS003G027082P03LogP5 = N3.frac (1193878769290718715043093520990300568915332784257947826104546931030056819633017301394567531468371276480336801) (728079284323134763938230414285829539972286119042738722595799490589517838256381547846798466925341960142651957432505249) := rfl
  have hBridge3 : q11EdgeS003G027082P03LogY = N3.frac (-64223803631) (485532010257) := rfl
  have hInt4 : (485532010257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (485532010257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (235741332984203553206049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-64223803631 : Int) * (-64223803631 : Int) * (235741332984203553206049 : Int) = (4124696952833248784161 : Int) * 485532010257 * 485532010257 := rfl
  have hBridge8 : (q11EdgeS003G027082P03LogY * q11EdgeS003G027082P03LogY) = N3.frac (4124696952833248784161) (235741332984203553206049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P03LogY ^ 2) = (q11EdgeS003G027082P03LogY * q11EdgeS003G027082P03LogY) := pow_two q11EdgeS003G027082P03LogY
  have hBridge10 : (q11EdgeS003G027082P03LogY ^ 2) = N3.frac (4124696952833248784161) (235741332984203553206049) := hBridge9.trans hBridge8
  have hInt11 : (728079284323134763938230414285829539972286119042738722595799490589517838256381547846798466925341960142651957432505249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (235741332984203553206049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (171638381004520726312850446807973525725497802214506202168906261688598912994255353794915607897885770614679202681428316389161384933959971051201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1193878769290718715043093520990300568915332784257947826104546931030056819633017301394567531468371276480336801 : Int) * (4124696952833248784161 : Int) * (171638381004520726312850446807973525725497802214506202168906261688598912994255353794915607897885770614679202681428316389161384933959971051201 : Int) = (4924388121745736718774726788331146675254323563017078613142088706463216371481678989931396187004655773829221964172306766857034208961 : Int) * 728079284323134763938230414285829539972286119042738722595799490589517838256381547846798466925341960142651957432505249 * 235741332984203553206049 := rfl
  have hBridge15 : (q11EdgeS003G027082P03LogP5 * (q11EdgeS003G027082P03LogY ^ 2)) = N3.frac (4924388121745736718774726788331146675254323563017078613142088706463216371481678989931396187004655773829221964172306766857034208961) (171638381004520726312850446807973525725497802214506202168906261688598912994255353794915607897885770614679202681428316389161384933959971051201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (171638381004520726312850446807973525725497802214506202168906261688598912994255353794915607897885770614679202681428316389161384933959971051201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (171638381004520726312850446807973525725497802214506202168906261688598912994255353794915607897885770614679202681428316389161384933959971051201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4924388121745736718774726788331146675254323563017078613142088706463216371481678989931396187004655773829221964172306766857034208961 : Int) * 171638381004520726312850446807973525725497802214506202168906261688598912994255353794915607897885770614679202681428316389161384933959971051201 = (4924388121745736718774726788331146675254323563017078613142088706463216371481678989931396187004655773829221964172306766857034208961 : Int) * 171638381004520726312850446807973525725497802214506202168906261688598912994255353794915607897885770614679202681428316389161384933959971051201 := rfl
  have hBridge19 : (q11EdgeS003G027082P03LogP5 * (q11EdgeS003G027082P03LogY ^ 2)) = q11EdgeS003G027082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P03LogY ^ 2) 5 q11EdgeS003G027082P03LogP5 q11EdgeS003G027082P03LogP6 q11EdgeS003G027082P03LogP5_exact hBridge19
def q11EdgeS003G027082P03LogPositive : QI := ⟨((1231656217595 : Rat) / 1099511627776), ((1231656217615 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G027082P03LogPositive_exact : logPos q11EdgeS003G027082P03LogArgument q11EdgeS003G027082P03LogK = q11EdgeS003G027082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G027082P03LogArgument q11EdgeS003G027082P03LogK q11EdgeS003G027082P03LogDown q11EdgeS003G027082P03LogUp q11EdgeS003G027082P03LogY q11EdgeS003G027082P03LogH0 q11EdgeS003G027082P03LogP6 q11EdgeS003G027082P03LogPositive
    q11EdgeS003G027082P03LogDown_exact q11EdgeS003G027082P03LogUp_exact q11EdgeS003G027082P03LogY_exact q11EdgeS003G027082P03LogH0_exact q11EdgeS003G027082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082P03LogDown = N3.frac (210654103313) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G027082P03LogUp = N3.frac (842616413253) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G027082P03LogY = N3.frac (-64223803631) (485532010257) := rfl
  have hBridge7 : q11EdgeS003G027082P03LogH0 = N3.frac (4475599071149130424928852883060389411557001368261017821529030727204108127343545938499198689853996588746263866133381236) (4449373404196934668511408087302291633163970727483403304752107998047053456011220570174879520099311978649539739865309855) := rfl
  have hBridge8 : q11EdgeS003G027082P03LogP6 = N3.frac (4924388121745736718774726788331146675254323563017078613142088706463216371481678989931396187004655773829221964172306766857034208961) (171638381004520726312850446807973525725497802214506202168906261688598912994255353794915607897885770614679202681428316389161384933959971051201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (210654103313 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 210654103312 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G027082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (485532010257 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 485532010256 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-64223803631 : Int) * 1 < (0 : Int) * 485532010257 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64223803630 rfl
  have hBridge16 : q11EdgeS003G027082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G027082P03LogY) = N3.frac (64223803631) (485532010257) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-64223803631) (485532010257))
  have hInt18 : (485532010257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4449373404196934668511408087302291633163970727483403304752107998047053456011220570174879520099311978649539739865309855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2160313213323769090319639886365569012692974316619319525160168197350153694572667244185238991436598381276311293984612736316343182735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-64223803631 : Int) * (4475599071149130424928852883060389411557001368261017821529030727204108127343545938499198689853996588746263866133381236 : Int) * (2160313213323769090319639886365569012692974316619319525160168197350153694572667244185238991436598381276311293984612736316343182735 : Int) = (-287439995876567749927038234707758655882228497838393924522071873589721770027003036029400139508035548976183915023461147754924067916 : Int) * 485532010257 * 4449373404196934668511408087302291633163970727483403304752107998047053456011220570174879520099311978649539739865309855 := rfl
  have hBridge22 : (q11EdgeS003G027082P03LogY * q11EdgeS003G027082P03LogH0) = N3.frac (-287439995876567749927038234707758655882228497838393924522071873589721770027003036029400139508035548976183915023461147754924067916) (2160313213323769090319639886365569012692974316619319525160168197350153694572667244185238991436598381276311293984612736316343182735) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2160313213323769090319639886365569012692974316619319525160168197350153694572667244185238991436598381276311293984612736316343182735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2160313213323769090319639886365569012692974316619319525160168197350153694572667244185238991436598381276311293984612736316343182735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-287439995876567749927038234707758655882228497838393924522071873589721770027003036029400139508035548976183915023461147754924067916 : Int) * (2160313213323769090319639886365569012692974316619319525160168197350153694572667244185238991436598381276311293984612736316343182735 : Int) = (-574879991753135499854076469415517311764456995676787849044143747179443540054006072058800279016071097952367830046922295509848135832 : Int) * 1 * 2160313213323769090319639886365569012692974316619319525160168197350153694572667244185238991436598381276311293984612736316343182735 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G027082P03LogY * q11EdgeS003G027082P03LogH0)) = N3.frac (-574879991753135499854076469415517311764456995676787849044143747179443540054006072058800279016071097952367830046922295509848135832) (2160313213323769090319639886365569012692974316619319525160168197350153694572667244185238991436598381276311293984612736316343182735) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (485532010257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (171638381004520726312850446807973525725497802214506202168906261688598912994255353794915607897885770614679202681428316389161384933959971051201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (83335928166381831251499992930476034801936852271244582665663510696660333563885841020830128808325664186700771831083835216472546753383777932059147004168657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (64223803631 : Int) * (4924388121745736718774726788331146675254323563017078613142088706463216371481678989931396187004655773829221964172306766857034208961 : Int) * (83335928166381831251499992930476034801936852271244582665663510696660333563885841020830128808325664186700771831083835216472546753383777932059147004168657 : Int) = (316262935733827115938014324179454866272592203494945110749727320985076408766703699963532414875849166501158300356514347242918664087360684537391 : Int) * 485532010257 * 171638381004520726312850446807973525725497802214506202168906261688598912994255353794915607897885770614679202681428316389161384933959971051201 := rfl
  have hBridge32 : ((-q11EdgeS003G027082P03LogY) * q11EdgeS003G027082P03LogP6) = N3.frac (316262935733827115938014324179454866272592203494945110749727320985076408766703699963532414875849166501158300356514347242918664087360684537391) (83335928166381831251499992930476034801936852271244582665663510696660333563885841020830128808325664186700771831083835216472546753383777932059147004168657) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (485532010257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (485532010257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (235741332984203553206049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-64223803631 : Int) * (-64223803631 : Int) * (235741332984203553206049 : Int) = (4124696952833248784161 : Int) * 485532010257 * 485532010257 := rfl
  have hBridge37 : (q11EdgeS003G027082P03LogY * q11EdgeS003G027082P03LogY) = N3.frac (4124696952833248784161) (235741332984203553206049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G027082P03LogY ^ 2) = (q11EdgeS003G027082P03LogY * q11EdgeS003G027082P03LogY) := pow_two q11EdgeS003G027082P03LogY
  have hBridge39 : (q11EdgeS003G027082P03LogY ^ 2) = N3.frac (4124696952833248784161) (235741332984203553206049) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (235741332984203553206049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (235741332984203553206049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 235741332984203553206049 - (4124696952833248784161 : Int) * 1) * (235741332984203553206049 : Int) = (231616636031370304421888 : Int) * 1 * 235741332984203553206049 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G027082P03LogY ^ 2)) = N3.frac (231616636031370304421888) (235741332984203553206049) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (83335928166381831251499992930476034801936852271244582665663510696660333563885841020830128808325664186700771831083835216472546753383777932059147004168657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (235741332984203553206049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (81877823876318965967325086663446507962824770825623489321316806545191905876982691062042633007353801441599197012826400732229050668607058733232455401078784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (231616636031370304421888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (316262935733827115938014324179454866272592203494945110749727320985076408766703699963532414875849166501158300356514347242918664087360684537391 : Int) * 235741332984203553206049 * (81877823876318965967325086663446507962824770825623489321316806545191905876982691062042633007353801441599197012826400732229050668607058733232455401078784 : Int) = (316262935733827115938014324179454866272592203494945110749727320985076408766703699963532414875849166501158300356514347242918664087360684537391 : Int) * 83335928166381831251499992930476034801936852271244582665663510696660333563885841020830128808325664186700771831083835216472546753383777932059147004168657 * (231616636031370304421888 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G027082P03LogY) * q11EdgeS003G027082P03LogP6) / ((1 : Rat) - (q11EdgeS003G027082P03LogY ^ 2))) = N3.frac (316262935733827115938014324179454866272592203494945110749727320985076408766703699963532414875849166501158300356514347242918664087360684537391) (81877823876318965967325086663446507962824770825623489321316806545191905876982691062042633007353801441599197012826400732229050668607058733232455401078784) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (81877823876318965967325086663446507962824770825623489321316806545191905876982691062042633007353801441599197012826400732229050668607058733232455401078784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (40938911938159482983662543331723253981412385412811744660658403272595952938491345531021316503676900720799598506413200366114525334303529366616227700539392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (316262935733827115938014324179454866272592203494945110749727320985076408766703699963532414875849166501158300356514347242918664087360684537391 : Int) * (40938911938159482983662543331723253981412385412811744660658403272595952938491345531021316503676900720799598506413200366114525334303529366616227700539392 : Int) = (316262935733827115938014324179454866272592203494945110749727320985076408766703699963532414875849166501158300356514347242918664087360684537391 : Int) * 1 * 81877823876318965967325086663446507962824770825623489321316806545191905876982691062042633007353801441599197012826400732229050668607058733232455401078784 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G027082P03LogY) * q11EdgeS003G027082P03LogP6) / ((1 : Rat) - (q11EdgeS003G027082P03LogY ^ 2)))) = N3.frac (316262935733827115938014324179454866272592203494945110749727320985076408766703699963532414875849166501158300356514347242918664087360684537391) (40938911938159482983662543331723253981412385412811744660658403272595952938491345531021316503676900720799598506413200366114525334303529366616227700539392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G027082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G027082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G027082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G027082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((842616413253 : Int) * 274877906944 - (210654103313 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS003G027082P03LogUp - q11EdgeS003G027082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (842616413252 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (210654103313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (842616413252 : Int) = (1 : Int) * 1099511627776 * (210654103313 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G027082P03LogUp - q11EdgeS003G027082P03LogDown) / q11EdgeS003G027082P03LogDown) = N3.frac (1) (842616413252) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2160313213323769090319639886365569012692974316619319525160168197350153694572667244185238991436598381276311293984612736316343182735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (40938911938159482983662543331723253981412385412811744660658403272595952938491345531021316503676900720799598506413200366114525334303529366616227700539392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2251640156598771564101439883244778968977681197704645956336212179992777411617024004206172407702229539643977917852726020136298893386694115163892523529666560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-574879991753135499854076469415517311764456995676787849044143747179443540054006072058800279016071097952367830046922295509848135832 : Int) * 40938911938159482983662543331723253981412385412811744660658403272595952938491345531021316503676900720799598506413200366114525334303529366616227700539392 - (316262935733827115938014324179454866272592203494945110749727320985076408766703699963532414875849166501158300356514347242918664087360684537391 : Int) * 2160313213323769090319639886365569012692974316619319525160168197350153694572667244185238991436598381276311293984612736316343182735) * (2251640156598771564101439883244778968977681197704645956336212179992777411617024004206172407702229539643977917852726020136298893386694115163892523529666560 : Int) = (-599182964169608624206136519623721553720396831941345243045442128111345476318902870040088224255888711824093831831562014342802280421725341612043582310065177 : Int) * 2160313213323769090319639886365569012692974316619319525160168197350153694572667244185238991436598381276311293984612736316343182735 * 40938911938159482983662543331723253981412385412811744660658403272595952938491345531021316503676900720799598506413200366114525334303529366616227700539392 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G027082P03LogY * q11EdgeS003G027082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G027082P03LogY) * q11EdgeS003G027082P03LogP6) / ((1 : Rat) - (q11EdgeS003G027082P03LogY ^ 2))))) = N3.frac (-599182964169608624206136519623721553720396831941345243045442128111345476318902870040088224255888711824093831831562014342802280421725341612043582310065177) (2251640156598771564101439883244778968977681197704645956336212179992777411617024004206172407702229539643977917852726020136298893386694115163892523529666560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G027082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2251640156598771564101439883244778968977681197704645956336212179992777411617024004206172407702229539643977917852726020136298893386694115163892523529666560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (214733138713719517145294178318479439637916679163422198899861543654706708108618164463631859560225442852399627480766870511655701960248385921849491456000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-599182964169608624206136519623721553720396831941345243045442128111345476318902870040088224255888711824093831831562014342802280421725341612043582310065177 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 2251640156598771564101439883244778968977681197704645956336212179992777411617024004206172407702229539643977917852726020136298893386694115163892523529666560) * (214733138713719517145294178318479439637916679163422198899861543654706708108618164463631859560225442852399627480766870511655701960248385921849491456000000000000000000000 : Int) = (240540798968732439651579953571637882272474461153279712376792654149454411674195830928969441834374970912351107674181436964313074676397678568464790477527287418032244666679 : Int) * 2251640156598771564101439883244778968977681197704645956336212179992777411617024004206172407702229539643977917852726020136298893386694115163892523529666560 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G027082P03LogY * q11EdgeS003G027082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G027082P03LogY) * q11EdgeS003G027082P03LogP6) / ((1 : Rat) - (q11EdgeS003G027082P03LogY ^ 2))))) + ((q11EdgeS003G027082P03LogK : Rat) * L2.lo)) = N3.frac (240540798968732439651579953571637882272474461153279712376792654149454411674195830928969441834374970912351107674181436964313074676397678568464790477527287418032244666679) (214733138713719517145294178318479439637916679163422198899861543654706708108618164463631859560225442852399627480766870511655701960248385921849491456000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2160313213323769090319639886365569012692974316619319525160168197350153694572667244185238991436598381276311293984612736316343182735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (40938911938159482983662543331723253981412385412811744660658403272595952938491345531021316503676900720799598506413200366114525334303529366616227700539392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2251640156598771564101439883244778968977681197704645956336212179992777411617024004206172407702229539643977917852726020136298893386694115163892523529666560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-574879991753135499854076469415517311764456995676787849044143747179443540054006072058800279016071097952367830046922295509848135832 : Int) * 40938911938159482983662543331723253981412385412811744660658403272595952938491345531021316503676900720799598506413200366114525334303529366616227700539392 + (316262935733827115938014324179454866272592203494945110749727320985076408766703699963532414875849166501158300356514347242918664087360684537391 : Int) * 2160313213323769090319639886365569012692974316619319525160168197350153694572667244185238991436598381276311293984612736316343182735) * (2251640156598771564101439883244778968977681197704645956336212179992777411617024004206172407702229539643977917852726020136298893386694115163892523529666560 : Int) = (-599182964134819701275415536870539978060656796651360100660998165928875471010544465075750817259900146187750423516434601303585702225004288562433907010952167 : Int) * 2160313213323769090319639886365569012692974316619319525160168197350153694572667244185238991436598381276311293984612736316343182735 * 40938911938159482983662543331723253981412385412811744660658403272595952938491345531021316503676900720799598506413200366114525334303529366616227700539392 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G027082P03LogY * q11EdgeS003G027082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G027082P03LogY) * q11EdgeS003G027082P03LogP6) / ((1 : Rat) - (q11EdgeS003G027082P03LogY ^ 2))))) = N3.frac (-599182964134819701275415536870539978060656796651360100660998165928875471010544465075750817259900146187750423516434601303585702225004288562433907010952167) (2251640156598771564101439883244778968977681197704645956336212179992777411617024004206172407702229539643977917852726020136298893386694115163892523529666560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2251640156598771564101439883244778968977681197704645956336212179992777411617024004206172407702229539643977917852726020136298893386694115163892523529666560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (842616413252 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2251640156598771564101439883244778968977681197704645956336212179992777411617024004206172407702229539643977917852726020136298893386694115163892523529666560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-599182964134819701275415536870539978060656796651360100660998165928875471010544465075750817259900146187750423516434601303585702225004288562433907010952167 : Int) * 842616413252 + (1 : Int) * 2251640156598771564101439883244778968977681197704645956336212179992777411617024004206172407702229539643977917852726020136298893386694115163892523529666560) * (2251640156598771564101439883244778968977681197704645956336212179992777411617024004206172407702229539643977917852726020136298893386694115163892523529666560 : Int) = (-599182964132147500590516966076254963293106861390895268590289963055882365598534748089867021849231524469111129854174932128398048494849604104148006482598887 : Int) * 2251640156598771564101439883244778968977681197704645956336212179992777411617024004206172407702229539643977917852726020136298893386694115163892523529666560 * 842616413252 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G027082P03LogY * q11EdgeS003G027082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G027082P03LogY) * q11EdgeS003G027082P03LogP6) / ((1 : Rat) - (q11EdgeS003G027082P03LogY ^ 2))))) + ((q11EdgeS003G027082P03LogUp - q11EdgeS003G027082P03LogDown) / q11EdgeS003G027082P03LogDown)) = N3.frac (-599182964132147500590516966076254963293106861390895268590289963055882365598534748089867021849231524469111129854174932128398048494849604104148006482598887) (2251640156598771564101439883244778968977681197704645956336212179992777411617024004206172407702229539643977917852726020136298893386694115163892523529666560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G027082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2251640156598771564101439883244778968977681197704645956336212179992777411617024004206172407702229539643977917852726020136298893386694115163892523529666560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (214733138713719517145294178318479439637916679163422198899861543654706708108618164463631859560225442852399627480766870511655701960248385921849491456000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-599182964132147500590516966076254963293106861390895268590289963055882365598534748089867021849231524469111129854174932128398048494849604104148006482598887 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 2251640156598771564101439883244778968977681197704645956336212179992777411617024004206172407702229539643977917852726020136298893386694115163892523529666560) * (214733138713719517145294178318479439637916679163422198899861543654706708108618164463631859560225442852399627480766870511655701960248385921849491456000000000000000000000 : Int) = (240540798972305010797603020460510423085490670785861378597753989088540601195321676486201989330206578288773517379609707427654996269356242330001214505374546770747525680841 : Int) * 2251640156598771564101439883244778968977681197704645956336212179992777411617024004206172407702229539643977917852726020136298893386694115163892523529666560 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G027082P03LogY * q11EdgeS003G027082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G027082P03LogY) * q11EdgeS003G027082P03LogP6) / ((1 : Rat) - (q11EdgeS003G027082P03LogY ^ 2))))) + ((q11EdgeS003G027082P03LogUp - q11EdgeS003G027082P03LogDown) / q11EdgeS003G027082P03LogDown)) + ((q11EdgeS003G027082P03LogK : Rat) * L2.hi)) = N3.frac (240540798972305010797603020460510423085490670785861378597753989088540601195321676486201989330206578288773517379609707427654996269356242330001214505374546770747525680841) (214733138713719517145294178318479439637916679163422198899861543654706708108618164463631859560225442852399627480766870511655701960248385921849491456000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (214733138713719517145294178318479439637916679163422198899861543654706708108618164463631859560225442852399627480766870511655701960248385921849491456000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1231656217595 : Int) * 214733138713719517145294178318479439637916679163422198899861543654706708108618164463631859560225442852399627480766870511655701960248385921849491456000000000000000000000 ≤ (240540798968732439651579953571637882272474461153279712376792654149454411674195830928969441834374970912351107674181436964313074676397678568464790477527287418032244666679 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 208342827821581320450229047622275337847320423383145982951984134065110575115619142992266610321465169727534860623600521851301959511359325717582768138437508315321838075904 rfl
  have hInt115 : (240540798968732439651579953571637882272474461153279712376792654149454411674195830928969441834374970912351107674181436964313074676397678568464790477527287418032244666679 : Int) * 1099511627776 < ((1231656217595 : Int)+1) * 214733138713719517145294178318479439637916679163422198899861543654706708108618164463631859560225442852399627480766870511655701960248385921849491456000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6390310892138196695065130696204101790596255780276215947877409589596132992999021471365249238760273124864766857166348660353742448889060204266723317562491684678161924095 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G027082P03LogY * q11EdgeS003G027082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G027082P03LogY) * q11EdgeS003G027082P03LogP6) / ((1 : Rat) - (q11EdgeS003G027082P03LogY ^ 2))))) + ((q11EdgeS003G027082P03LogK : Rat) * L2.lo))) = N3.frac (1231656217595) 1099511627776 := root129_rdn_cert (1231656217595 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (214733138713719517145294178318479439637916679163422198899861543654706708108618164463631859560225442852399627480766870511655701960248385921849491456000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1231656217615 : Int)-1) * 214733138713719517145294178318479439637916679163422198899861543654706708108618164463631859560225442852399627480766870511655701960248385921849491456000000000000000000000 < (240540798972305010797603020460510423085490670785861378597753989088540601195321676486201989330206578288773517379609707427654996269356242330001214505374546770747525680841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56496708370302558517615110279613086120422231141636074287212850959995509829010085092304479917914214111760258846487929663476963432639074774940914478856261665850566639615 rfl
  have hInt119 : (240540798972305010797603020460510423085490670785861378597753989088540601195321676486201989330206578288773517379609707427654996269356242330001214505374546770747525680841 : Int) * 1099511627776 ≤ (1231656217615 : Int) * 214733138713719517145294178318479439637916679163422198899861543654706708108618164463631859560225442852399627480766870511655701960248385921849491456000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 158236430343416958627679068038866353517494448021786124612648692694711198279608079371327379642311228740639368634278940848178738527609311146908576977143738334149433360384 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G027082P03LogY * q11EdgeS003G027082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G027082P03LogY) * q11EdgeS003G027082P03LogP6) / ((1 : Rat) - (q11EdgeS003G027082P03LogY ^ 2))))) + ((q11EdgeS003G027082P03LogUp - q11EdgeS003G027082P03LogDown) / q11EdgeS003G027082P03LogDown)) + ((q11EdgeS003G027082P03LogK : Rat) * L2.hi))) = N3.frac (1231656217615) 1099511627776 := root129_rup_cert (1231656217615 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G027082P03LogPositive.lo = N3.frac (1231656217595) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G027082P03LogPositive.hi = N3.frac (1231656217615) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1231656217595 : Int) * 1099511627776 = (1231656217595 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G027082P03LogY * q11EdgeS003G027082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G027082P03LogY) * q11EdgeS003G027082P03LogP6) / ((1 : Rat) - (q11EdgeS003G027082P03LogY ^ 2))))) + ((q11EdgeS003G027082P03LogK : Rat) * L2.lo))) = q11EdgeS003G027082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1231656217615 : Int) * 1099511627776 = (1231656217615 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G027082P03LogY * q11EdgeS003G027082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G027082P03LogY) * q11EdgeS003G027082P03LogP6) / ((1 : Rat) - (q11EdgeS003G027082P03LogY ^ 2))))) + ((q11EdgeS003G027082P03LogUp - q11EdgeS003G027082P03LogDown) / q11EdgeS003G027082P03LogDown)) + ((q11EdgeS003G027082P03LogK : Rat) * L2.hi))) = q11EdgeS003G027082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G027082P03LogValue : QI := ⟨((1231656217595 : Rat) / 1099511627776), ((1231656217615 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G027082P03LogValue_exact : logI q11EdgeS003G027082P03LogArgument = q11EdgeS003G027082P03LogValue := by
  refine q11LogI082_exact q11EdgeS003G027082P03LogArgument q11EdgeS003G027082P03LogK q11EdgeS003G027082P03LogPositive q11EdgeS003G027082P03LogValue q11EdgeS003G027082P03LogK_exact q11EdgeS003G027082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082P03LogArgument = N3.frac (3169853978796078166214068481512801) (1034068187262947292764486626562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1034068187262947292764486626562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1034068187262947292764486626562499 rfl
  have hInt7 : (0 : Int) * 1034068187262947292764486626562500 < (3169853978796078166214068481512801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3169853978796078166214068481512800 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G027082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G027082P03LogPositive.lo = N3.frac (1231656217595) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G027082P03LogPositive.hi = N3.frac (1231656217615) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G027082P03LogValue.lo = N3.frac (1231656217595) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G027082P03LogValue.hi = N3.frac (1231656217615) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1231656217595 : Int) * 1099511627776 = (1231656217595 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G027082P03LogPositive.lo = q11EdgeS003G027082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1231656217615 : Int) * 1099511627776 = (1231656217615 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G027082P03LogPositive.hi = q11EdgeS003G027082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G027082P03AtanMagnitude : Rat := ((54965697378995151 : Rat) / 12191230062500000)
def q11EdgeS003G027082P03AtanReduced : Rat := ((12191230062500000 : Rat) / 54965697378995151)
def q11EdgeS003G027082P03AtanRatio : Rat := ((-6200777128995151 : Rat) / 232054019578480604)
def q11EdgeS003G027082P03AtanDown : Rat := ((-14690171209 : Rat) / 549755813888)
def q11EdgeS003G027082P03AtanUp : Rat := ((-29380342417 : Rat) / 1099511627776)
def q11EdgeS003G027082P03AtanIndex : Nat := 1
theorem q11EdgeS003G027082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G027082P03AtanArgument = q11EdgeS003G027082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G027082P03AtanArgument = N3.frac (54965697378995151) (12191230062500000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12191230062500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12191230062499999 rfl
  have hInt5 : (0 : Int) * 12191230062500000 ≤ (54965697378995151 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54965697378995151 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G027082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G027082P03AtanMagnitude = N3.frac (54965697378995151) (12191230062500000) := rfl
  have hInt8 : (12191230062500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12191230062500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (54965697378995151 : Int) * 12191230062500000 = (54965697378995151 : Int) * 12191230062500000 := rfl
  have hBridge11 : q11EdgeS003G027082P03AtanArgument = q11EdgeS003G027082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G027082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G027082P03AtanMagnitude = q11EdgeS003G027082P03AtanReduced := by
  have hBridge1 : q11EdgeS003G027082P03AtanMagnitude = N3.frac (54965697378995151) (12191230062500000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12191230062500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12191230062499999 rfl
  have hInt5 : (1 : Int) * 12191230062500000 < (54965697378995151 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42774467316495150 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G027082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (12191230062500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (54965697378995151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (54965697378995151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 12191230062500000 * (54965697378995151 : Int) = (12191230062500000 : Int) * 1 * (54965697378995151 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G027082P03AtanMagnitude) = N3.frac (12191230062500000) (54965697378995151) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G027082P03AtanReduced = N3.frac (12191230062500000) (54965697378995151) := rfl
  have hInt14 : (54965697378995151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (54965697378995151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (12191230062500000 : Int) * 54965697378995151 = (12191230062500000 : Int) * 54965697378995151 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G027082P03AtanMagnitude) = q11EdgeS003G027082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G027082P03AtanIndex_exact : atIdx q11EdgeS003G027082P03AtanReduced = q11EdgeS003G027082P03AtanIndex := by
  have hBridge1 : q11EdgeS003G027082P03AtanReduced = N3.frac (12191230062500000) (54965697378995151) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (54965697378995151 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54965697378995150 rfl
  have hInt12 : (1 : Int) * 54965697378995151 ≤ (12191230062500000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42564143121004849 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G027082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (54965697378995151 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54965697378995150 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (12191230062500000 : Int) * 8 < (3 : Int) * 54965697378995151 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67367251636985452 rfl
  have hBridge25 : q11EdgeS003G027082P03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G027082P03AtanIndex]
theorem q11EdgeS003G027082P03AtanRatio_exact : (q11EdgeS003G027082P03AtanReduced - (q11EdgeS003G027082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G027082P03AtanReduced * ((q11EdgeS003G027082P03AtanIndex : Rat) / 4)) = q11EdgeS003G027082P03AtanRatio := by
  have hBridge1 : q11EdgeS003G027082P03AtanReduced = N3.frac (12191230062500000) (54965697378995151) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G027082P03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G027082P03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G027082P03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G027082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (54965697378995151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (219862789515980604 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((12191230062500000 : Int) * 4 - (1 : Int) * 54965697378995151) * (219862789515980604 : Int) = (-6200777128995151 : Int) * 54965697378995151 * 4 := rfl
  have hBridge16 : (q11EdgeS003G027082P03AtanReduced - ((q11EdgeS003G027082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-6200777128995151) (219862789515980604) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (54965697378995151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (54965697378995151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12191230062500000 : Int) * (1 : Int) * (54965697378995151 : Int) = (3047807515625000 : Int) * 54965697378995151 * 4 := rfl
  have hBridge22 : (q11EdgeS003G027082P03AtanReduced * ((q11EdgeS003G027082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (3047807515625000) (54965697378995151) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (54965697378995151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54965697378995151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 54965697378995151 + (3047807515625000 : Int) * 1) * (54965697378995151 : Int) = (58013504894620151 : Int) * 1 * 54965697378995151 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G027082P03AtanReduced * ((q11EdgeS003G027082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (58013504894620151) (54965697378995151) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (219862789515980604 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (54965697378995151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (232054019578480604 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (58013504894620151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-6200777128995151 : Int) * 54965697378995151 * (232054019578480604 : Int) = (-6200777128995151 : Int) * 219862789515980604 * (58013504894620151 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G027082P03AtanReduced - ((q11EdgeS003G027082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G027082P03AtanReduced * ((q11EdgeS003G027082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-6200777128995151) (232054019578480604) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G027082P03AtanRatio = N3.frac (-6200777128995151) (232054019578480604) := rfl
  have hInt35 : (232054019578480604 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (232054019578480604 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-6200777128995151 : Int) * 232054019578480604 = (-6200777128995151 : Int) * 232054019578480604 := rfl
  have hBridge38 : ((q11EdgeS003G027082P03AtanReduced - ((q11EdgeS003G027082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G027082P03AtanReduced * ((q11EdgeS003G027082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G027082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G027082P03AtanDown_exact : rdn q11EdgeS003G027082P03AtanRatio = q11EdgeS003G027082P03AtanDown := by
  have hBridge1 : q11EdgeS003G027082P03AtanRatio = N3.frac (-6200777128995151) (232054019578480604) := rfl
  have hInt2 : 0 < (232054019578480604 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-29380342418 : Int) * 232054019578480604 ≤ (-6200777128995151 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 111385766470546296 rfl
  have hInt4 : (-6200777128995151 : Int) * 1099511627776 < ((-29380342418 : Int)+1) * 232054019578480604 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 120668253107934307 rfl
  have hBridge5 : (rdn q11EdgeS003G027082P03AtanRatio) = N3.frac (-29380342418) 1099511627776 := root129_rdn_cert (-29380342418 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G027082P03AtanDown = N3.frac (-14690171209) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-29380342418 : Int) * 549755813888 = (-14690171209 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G027082P03AtanRatio) = q11EdgeS003G027082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G027082P03AtanUp_exact : rup q11EdgeS003G027082P03AtanRatio = q11EdgeS003G027082P03AtanUp := by
  have hBridge1 : q11EdgeS003G027082P03AtanRatio = N3.frac (-6200777128995151) (232054019578480604) := rfl
  have hInt2 : 0 < (232054019578480604 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-29380342417 : Int)-1) * 232054019578480604 < (-6200777128995151 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 111385766470546295 rfl
  have hInt4 : (-6200777128995151 : Int) * 1099511627776 ≤ (-29380342417 : Int) * 232054019578480604 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 120668253107934308 rfl
  have hBridge5 : (rup q11EdgeS003G027082P03AtanRatio) = N3.frac (-29380342417) 1099511627776 := root129_rup_cert (-29380342417 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G027082P03AtanUp = N3.frac (-29380342417) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-29380342417 : Int) * 1099511627776 = (-29380342417 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G027082P03AtanRatio) = q11EdgeS003G027082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G027082P03AtanH0 : Rat := ((1247958587858353455397781480029884555838418380297195219195653759028065149751964233624151939926906846641699613077383299331 : Rat) / (495 * 2 ^ 390))
def q11EdgeS003G027082P03AtanH1 : Rat := ((1376120890644066581692462005031462910621077562468803493523102809791771871286587075050024933918829 : Rat) / (495 * 2 ^ 312))
def q11EdgeS003G027082P03AtanH2 : Rat := ((2731698399463759811548107317022956695945855809617054030304503729861232931 : Rat) / (495 * 2 ^ 234))
def q11EdgeS003G027082P03AtanH3 : Rat := ((9038022229408816010648742734185561106074143166879 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G027082P03AtanH4 : Rat := ((3322603793768882637746855 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G027082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G027082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G027082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G027082P03AtanP1 : Rat := ((215801130149732521681 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G027082P03AtanP2 : Rat := ((46570127773901794775438427108951135065761 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G027082P03AtanP3 : Rat := ((10049886204825454488160399567712434875345412090333618293264241 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G027082P03AtanP4 : Rat := ((2168776800877539335364196018933010747229074251955614352854852628011696181794509121 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G027082P03AtanP5 : Rat := ((468024484671894399549688440785594923990199510622009658294798805846907694617761622569237984446884752401 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G027082P03AtanP6 : Rat := ((101000212729940976961867537021385673416073339946522782386657106380830651190212892172234779441598319977747925111791049306081 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G027082P03AtanH6_exact : hsum (-q11EdgeS003G027082P03AtanDown ^ 2) 6 0 = q11EdgeS003G027082P03AtanH6 := by
  have hBridge1 : q11EdgeS003G027082P03AtanDown = N3.frac (-14690171209) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14690171209 : Int) * (-14690171209 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (215801130149732521681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G027082P03AtanDown * q11EdgeS003G027082P03AtanDown) = N3.frac (215801130149732521681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P03AtanDown ^ 2) = (q11EdgeS003G027082P03AtanDown * q11EdgeS003G027082P03AtanDown) := pow_two q11EdgeS003G027082P03AtanDown
  have hBridge8 : (q11EdgeS003G027082P03AtanDown ^ 2) = N3.frac (215801130149732521681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082P03AtanDown ^ 2)) = N3.frac (-215801130149732521681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (215801130149732521681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G027082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G027082P03AtanH5_exact : hsum (-q11EdgeS003G027082P03AtanDown ^ 2) 5 1 = q11EdgeS003G027082P03AtanH5 := by
  have hBridge1 : q11EdgeS003G027082P03AtanDown = N3.frac (-14690171209) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14690171209 : Int) * (-14690171209 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (215801130149732521681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G027082P03AtanDown * q11EdgeS003G027082P03AtanDown) = N3.frac (215801130149732521681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P03AtanDown ^ 2) = (q11EdgeS003G027082P03AtanDown * q11EdgeS003G027082P03AtanDown) := pow_two q11EdgeS003G027082P03AtanDown
  have hBridge8 : (q11EdgeS003G027082P03AtanDown ^ 2) = N3.frac (215801130149732521681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082P03AtanDown ^ 2)) = N3.frac (-215801130149732521681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (215801130149732521681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-215801130149732521681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G027082P03AtanDown ^ 2)) * q11EdgeS003G027082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G027082P03AtanDown ^ 2)) * q11EdgeS003G027082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G027082P03AtanDown ^ 2)) * q11EdgeS003G027082P03AtanH6)) = q11EdgeS003G027082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082P03AtanDown ^ 2) 5 0 q11EdgeS003G027082P03AtanH6 q11EdgeS003G027082P03AtanH5 q11EdgeS003G027082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_00b13770dd6681bb : q11EdgeS003G027082P03AtanH4 = N3.frac (3322603793768882637746855) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G027082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P03AtanH4_exact : hsum (-q11EdgeS003G027082P03AtanDown ^ 2) 4 2 = q11EdgeS003G027082P03AtanH4 := by
  have hBridge1 : q11EdgeS003G027082P03AtanDown = N3.frac (-14690171209) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14690171209 : Int) * (-14690171209 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (215801130149732521681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G027082P03AtanDown * q11EdgeS003G027082P03AtanDown) = N3.frac (215801130149732521681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P03AtanDown ^ 2) = (q11EdgeS003G027082P03AtanDown * q11EdgeS003G027082P03AtanDown) := pow_two q11EdgeS003G027082P03AtanDown
  have hBridge8 : (q11EdgeS003G027082P03AtanDown ^ 2) = N3.frac (215801130149732521681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082P03AtanDown ^ 2)) = N3.frac (-215801130149732521681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (215801130149732521681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082P03AtanH4 = N3.frac (3322603793768882637746855) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_00b13770dd6681bb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-215801130149732521681 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-215801130149732521681 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G027082P03AtanDown ^ 2)) * q11EdgeS003G027082P03AtanH5) = N3.frac (-215801130149732521681) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-215801130149732521681 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3322603793768882637746855 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G027082P03AtanDown ^ 2)) * q11EdgeS003G027082P03AtanH5)) = N3.frac (3322603793768882637746855) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3322603793768882637746855 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3322603793768882637746855 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G027082P03AtanDown ^ 2)) * q11EdgeS003G027082P03AtanH5)) = q11EdgeS003G027082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082P03AtanDown ^ 2) 4 1 q11EdgeS003G027082P03AtanH5 q11EdgeS003G027082P03AtanH4 q11EdgeS003G027082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_55eb4212a1bebedd : q11EdgeS003G027082P03AtanH3 = N3.frac (9038022229408816010648742734185561106074143166879) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G027082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P03AtanH3_exact : hsum (-q11EdgeS003G027082P03AtanDown ^ 2) 3 3 = q11EdgeS003G027082P03AtanH3 := by
  have hBridge1 : q11EdgeS003G027082P03AtanDown = N3.frac (-14690171209) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14690171209 : Int) * (-14690171209 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (215801130149732521681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G027082P03AtanDown * q11EdgeS003G027082P03AtanDown) = N3.frac (215801130149732521681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P03AtanDown ^ 2) = (q11EdgeS003G027082P03AtanDown * q11EdgeS003G027082P03AtanDown) := pow_two q11EdgeS003G027082P03AtanDown
  have hBridge8 : (q11EdgeS003G027082P03AtanDown ^ 2) = N3.frac (215801130149732521681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082P03AtanDown ^ 2)) = N3.frac (-215801130149732521681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (215801130149732521681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082P03AtanH3 = N3.frac (9038022229408816010648742734185561106074143166879) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_55eb4212a1bebedd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082P03AtanH4 = N3.frac (3322603793768882637746855) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_00b13770dd6681bb
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-215801130149732521681 : Int) * (3322603793768882637746855 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-717021653735113676651024035205725435277063255 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G027082P03AtanDown ^ 2)) * q11EdgeS003G027082P03AtanH4) = N3.frac (-717021653735113676651024035205725435277063255) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-717021653735113676651024035205725435277063255 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9038022229408816010648742734185561106074143166879 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G027082P03AtanDown ^ 2)) * q11EdgeS003G027082P03AtanH4)) = N3.frac (9038022229408816010648742734185561106074143166879) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9038022229408816010648742734185561106074143166879 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9038022229408816010648742734185561106074143166879 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G027082P03AtanDown ^ 2)) * q11EdgeS003G027082P03AtanH4)) = q11EdgeS003G027082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082P03AtanDown ^ 2) 3 2 q11EdgeS003G027082P03AtanH4 q11EdgeS003G027082P03AtanH3 q11EdgeS003G027082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_cd2de41baf5911e3 : q11EdgeS003G027082P03AtanH2 = N3.frac (2731698399463759811548107317022956695945855809617054030304503729861232931) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G027082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P03AtanH2_exact : hsum (-q11EdgeS003G027082P03AtanDown ^ 2) 2 4 = q11EdgeS003G027082P03AtanH2 := by
  have hBridge1 : q11EdgeS003G027082P03AtanDown = N3.frac (-14690171209) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14690171209 : Int) * (-14690171209 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (215801130149732521681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G027082P03AtanDown * q11EdgeS003G027082P03AtanDown) = N3.frac (215801130149732521681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P03AtanDown ^ 2) = (q11EdgeS003G027082P03AtanDown * q11EdgeS003G027082P03AtanDown) := pow_two q11EdgeS003G027082P03AtanDown
  have hBridge8 : (q11EdgeS003G027082P03AtanDown ^ 2) = N3.frac (215801130149732521681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082P03AtanDown ^ 2)) = N3.frac (-215801130149732521681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (215801130149732521681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082P03AtanH2 = N3.frac (2731698399463759811548107317022956695945855809617054030304503729861232931) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_cd2de41baf5911e3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082P03AtanH3 = N3.frac (9038022229408816010648742734185561106074143166879) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_55eb4212a1bebedd
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-215801130149732521681 : Int) * (9038022229408816010648742734185561106074143166879 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-278630773060689655211200887749076644956668672483809107971172552657657 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G027082P03AtanDown ^ 2)) * q11EdgeS003G027082P03AtanH3) = N3.frac (-278630773060689655211200887749076644956668672483809107971172552657657) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-278630773060689655211200887749076644956668672483809107971172552657657 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2731698399463759811548107317022956695945855809617054030304503729861232931 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G027082P03AtanDown ^ 2)) * q11EdgeS003G027082P03AtanH3)) = N3.frac (2731698399463759811548107317022956695945855809617054030304503729861232931) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2731698399463759811548107317022956695945855809617054030304503729861232931 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2731698399463759811548107317022956695945855809617054030304503729861232931 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G027082P03AtanDown ^ 2)) * q11EdgeS003G027082P03AtanH3)) = q11EdgeS003G027082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082P03AtanDown ^ 2) 2 3 q11EdgeS003G027082P03AtanH3 q11EdgeS003G027082P03AtanH2 q11EdgeS003G027082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b73bbf7c934b047b : q11EdgeS003G027082P03AtanH1 = N3.frac (1376120890644066581692462005031462910621077562468803493523102809791771871286587075050024933918829) (((495 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G027082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P03AtanH1_exact : hsum (-q11EdgeS003G027082P03AtanDown ^ 2) 1 5 = q11EdgeS003G027082P03AtanH1 := by
  have hBridge1 : q11EdgeS003G027082P03AtanDown = N3.frac (-14690171209) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14690171209 : Int) * (-14690171209 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (215801130149732521681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G027082P03AtanDown * q11EdgeS003G027082P03AtanDown) = N3.frac (215801130149732521681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P03AtanDown ^ 2) = (q11EdgeS003G027082P03AtanDown * q11EdgeS003G027082P03AtanDown) := pow_two q11EdgeS003G027082P03AtanDown
  have hBridge8 : (q11EdgeS003G027082P03AtanDown ^ 2) = N3.frac (215801130149732521681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082P03AtanDown ^ 2)) = N3.frac (-215801130149732521681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (215801130149732521681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082P03AtanH1 = N3.frac (1376120890644066581692462005031462910621077562468803493523102809791771871286587075050024933918829) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b73bbf7c934b047b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082P03AtanH2 = N3.frac (2731698399463759811548107317022956695945855809617054030304503729861232931) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_cd2de41baf5911e3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-215801130149732521681 : Int) * (2731698399463759811548107317022956695945855809617054030304503729861232931 : Int) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (-589503601832494851204329023131225743946836706382862106826351499893186345466404456962348677011 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G027082P03AtanDown ^ 2)) * q11EdgeS003G027082P03AtanH2) = N3.frac (-589503601832494851204329023131225743946836706382862106826351499893186345466404456962348677011) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 312 : Nat) : Int) + (-589503601832494851204329023131225743946836706382862106826351499893186345466404456962348677011 : Int) * 3) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (1376120890644066581692462005031462910621077562468803493523102809791771871286587075050024933918829 : Int) * 3 * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G027082P03AtanDown ^ 2)) * q11EdgeS003G027082P03AtanH2)) = N3.frac (1376120890644066581692462005031462910621077562468803493523102809791771871286587075050024933918829) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1376120890644066581692462005031462910621077562468803493523102809791771871286587075050024933918829 : Int) * ((495 * 2 ^ 312 : Nat) : Int) = (1376120890644066581692462005031462910621077562468803493523102809791771871286587075050024933918829 : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G027082P03AtanDown ^ 2)) * q11EdgeS003G027082P03AtanH2)) = q11EdgeS003G027082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082P03AtanDown ^ 2) 1 4 q11EdgeS003G027082P03AtanH2 q11EdgeS003G027082P03AtanH1 q11EdgeS003G027082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_616320b91cdca7d1 : q11EdgeS003G027082P03AtanH0 = N3.frac (1247958587858353455397781480029884555838418380297195219195653759028065149751964233624151939926906846641699613077383299331) (((495 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G027082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P03AtanH0_exact : hsum (-q11EdgeS003G027082P03AtanDown ^ 2) 0 6 = q11EdgeS003G027082P03AtanH0 := by
  have hBridge1 : q11EdgeS003G027082P03AtanDown = N3.frac (-14690171209) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14690171209 : Int) * (-14690171209 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (215801130149732521681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G027082P03AtanDown * q11EdgeS003G027082P03AtanDown) = N3.frac (215801130149732521681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082P03AtanDown ^ 2) = (q11EdgeS003G027082P03AtanDown * q11EdgeS003G027082P03AtanDown) := pow_two q11EdgeS003G027082P03AtanDown
  have hBridge8 : (q11EdgeS003G027082P03AtanDown ^ 2) = N3.frac (215801130149732521681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082P03AtanDown ^ 2)) = N3.frac (-215801130149732521681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (215801130149732521681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082P03AtanH0 = N3.frac (1247958587858353455397781480029884555838418380297195219195653759028065149751964233624151939926906846641699613077383299331) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_616320b91cdca7d1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082P03AtanH1 = N3.frac (1376120890644066581692462005031462910621077562468803493523102809791771871286587075050024933918829) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b73bbf7c934b047b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-215801130149732521681 : Int) * (1376120890644066581692462005031462910621077562468803493523102809791771871286587075050024933918829 : Int) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (-296968443423646047218510342665129506507759791150131244948176018439315969067398545452015027847280859054361655536631549 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G027082P03AtanDown ^ 2)) * q11EdgeS003G027082P03AtanH1) = N3.frac (-296968443423646047218510342665129506507759791150131244948176018439315969067398545452015027847280859054361655536631549) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 390 : Nat) : Int) + (-296968443423646047218510342665129506507759791150131244948176018439315969067398545452015027847280859054361655536631549 : Int) * 1) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (1247958587858353455397781480029884555838418380297195219195653759028065149751964233624151939926906846641699613077383299331 : Int) * 1 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G027082P03AtanDown ^ 2)) * q11EdgeS003G027082P03AtanH1)) = N3.frac (1247958587858353455397781480029884555838418380297195219195653759028065149751964233624151939926906846641699613077383299331) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1247958587858353455397781480029884555838418380297195219195653759028065149751964233624151939926906846641699613077383299331 : Int) * ((495 * 2 ^ 390 : Nat) : Int) = (1247958587858353455397781480029884555838418380297195219195653759028065149751964233624151939926906846641699613077383299331 : Int) * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G027082P03AtanDown ^ 2)) * q11EdgeS003G027082P03AtanH1)) = q11EdgeS003G027082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082P03AtanDown ^ 2) 0 5 q11EdgeS003G027082P03AtanH1 q11EdgeS003G027082P03AtanH0 q11EdgeS003G027082P03AtanH1_exact hBridge33
theorem q11EdgeS003G027082P03AtanP0_exact : (q11EdgeS003G027082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G027082P03AtanP0 := by
  have hBridge1 : q11EdgeS003G027082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G027082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4ef877e44ab1c253 : q11EdgeS003G027082P03AtanP1 = N3.frac (215801130149732521681) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G027082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P03AtanP1_exact : (q11EdgeS003G027082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G027082P03AtanP1 := by
  have hBridge1 : q11EdgeS003G027082P03AtanP1 = N3.frac (215801130149732521681) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4ef877e44ab1c253
  have hBridge2 : q11EdgeS003G027082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G027082P03AtanDown = N3.frac (-14690171209) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14690171209 : Int) * (-14690171209 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (215801130149732521681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G027082P03AtanDown * q11EdgeS003G027082P03AtanDown) = N3.frac (215801130149732521681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P03AtanDown ^ 2) = (q11EdgeS003G027082P03AtanDown * q11EdgeS003G027082P03AtanDown) := pow_two q11EdgeS003G027082P03AtanDown
  have hBridge10 : (q11EdgeS003G027082P03AtanDown ^ 2) = N3.frac (215801130149732521681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (215801130149732521681 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (215801130149732521681 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082P03AtanP0 * (q11EdgeS003G027082P03AtanDown ^ 2)) = N3.frac (215801130149732521681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (215801130149732521681 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (215801130149732521681 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082P03AtanP0 * (q11EdgeS003G027082P03AtanDown ^ 2)) = q11EdgeS003G027082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P03AtanDown ^ 2) 0 q11EdgeS003G027082P03AtanP0 q11EdgeS003G027082P03AtanP1 q11EdgeS003G027082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ca7729c90c91d1a2 : q11EdgeS003G027082P03AtanP2 = N3.frac (46570127773901794775438427108951135065761) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G027082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P03AtanP2_exact : (q11EdgeS003G027082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G027082P03AtanP2 := by
  have hBridge1 : q11EdgeS003G027082P03AtanP2 = N3.frac (46570127773901794775438427108951135065761) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ca7729c90c91d1a2
  have hBridge2 : q11EdgeS003G027082P03AtanP1 = N3.frac (215801130149732521681) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4ef877e44ab1c253
  have hBridge3 : q11EdgeS003G027082P03AtanDown = N3.frac (-14690171209) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14690171209 : Int) * (-14690171209 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (215801130149732521681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G027082P03AtanDown * q11EdgeS003G027082P03AtanDown) = N3.frac (215801130149732521681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P03AtanDown ^ 2) = (q11EdgeS003G027082P03AtanDown * q11EdgeS003G027082P03AtanDown) := pow_two q11EdgeS003G027082P03AtanDown
  have hBridge10 : (q11EdgeS003G027082P03AtanDown ^ 2) = N3.frac (215801130149732521681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (215801130149732521681 : Int) * (215801130149732521681 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (46570127773901794775438427108951135065761 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082P03AtanP1 * (q11EdgeS003G027082P03AtanDown ^ 2)) = N3.frac (46570127773901794775438427108951135065761) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (46570127773901794775438427108951135065761 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (46570127773901794775438427108951135065761 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082P03AtanP1 * (q11EdgeS003G027082P03AtanDown ^ 2)) = q11EdgeS003G027082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P03AtanDown ^ 2) 1 q11EdgeS003G027082P03AtanP1 q11EdgeS003G027082P03AtanP2 q11EdgeS003G027082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6301574200814166 : q11EdgeS003G027082P03AtanP3 = N3.frac (10049886204825454488160399567712434875345412090333618293264241) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G027082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P03AtanP3_exact : (q11EdgeS003G027082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G027082P03AtanP3 := by
  have hBridge1 : q11EdgeS003G027082P03AtanP3 = N3.frac (10049886204825454488160399567712434875345412090333618293264241) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6301574200814166
  have hBridge2 : q11EdgeS003G027082P03AtanP2 = N3.frac (46570127773901794775438427108951135065761) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ca7729c90c91d1a2
  have hBridge3 : q11EdgeS003G027082P03AtanDown = N3.frac (-14690171209) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14690171209 : Int) * (-14690171209 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (215801130149732521681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G027082P03AtanDown * q11EdgeS003G027082P03AtanDown) = N3.frac (215801130149732521681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P03AtanDown ^ 2) = (q11EdgeS003G027082P03AtanDown * q11EdgeS003G027082P03AtanDown) := pow_two q11EdgeS003G027082P03AtanDown
  have hBridge10 : (q11EdgeS003G027082P03AtanDown ^ 2) = N3.frac (215801130149732521681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (46570127773901794775438427108951135065761 : Int) * (215801130149732521681 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (10049886204825454488160399567712434875345412090333618293264241 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082P03AtanP2 * (q11EdgeS003G027082P03AtanDown ^ 2)) = N3.frac (10049886204825454488160399567712434875345412090333618293264241) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10049886204825454488160399567712434875345412090333618293264241 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (10049886204825454488160399567712434875345412090333618293264241 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082P03AtanP2 * (q11EdgeS003G027082P03AtanDown ^ 2)) = q11EdgeS003G027082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P03AtanDown ^ 2) 2 q11EdgeS003G027082P03AtanP2 q11EdgeS003G027082P03AtanP3 q11EdgeS003G027082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_205e30f673c170a8 : q11EdgeS003G027082P03AtanP4 = N3.frac (2168776800877539335364196018933010747229074251955614352854852628011696181794509121) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G027082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P03AtanP4_exact : (q11EdgeS003G027082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G027082P03AtanP4 := by
  have hBridge1 : q11EdgeS003G027082P03AtanP4 = N3.frac (2168776800877539335364196018933010747229074251955614352854852628011696181794509121) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_205e30f673c170a8
  have hBridge2 : q11EdgeS003G027082P03AtanP3 = N3.frac (10049886204825454488160399567712434875345412090333618293264241) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6301574200814166
  have hBridge3 : q11EdgeS003G027082P03AtanDown = N3.frac (-14690171209) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14690171209 : Int) * (-14690171209 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (215801130149732521681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G027082P03AtanDown * q11EdgeS003G027082P03AtanDown) = N3.frac (215801130149732521681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P03AtanDown ^ 2) = (q11EdgeS003G027082P03AtanDown * q11EdgeS003G027082P03AtanDown) := pow_two q11EdgeS003G027082P03AtanDown
  have hBridge10 : (q11EdgeS003G027082P03AtanDown ^ 2) = N3.frac (215801130149732521681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10049886204825454488160399567712434875345412090333618293264241 : Int) * (215801130149732521681 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (2168776800877539335364196018933010747229074251955614352854852628011696181794509121 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082P03AtanP3 * (q11EdgeS003G027082P03AtanDown ^ 2)) = N3.frac (2168776800877539335364196018933010747229074251955614352854852628011696181794509121) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2168776800877539335364196018933010747229074251955614352854852628011696181794509121 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (2168776800877539335364196018933010747229074251955614352854852628011696181794509121 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082P03AtanP3 * (q11EdgeS003G027082P03AtanDown ^ 2)) = q11EdgeS003G027082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P03AtanDown ^ 2) 3 q11EdgeS003G027082P03AtanP3 q11EdgeS003G027082P03AtanP4 q11EdgeS003G027082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_51de06d881597ec9 : q11EdgeS003G027082P03AtanP5 = N3.frac (468024484671894399549688440785594923990199510622009658294798805846907694617761622569237984446884752401) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G027082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P03AtanP5_exact : (q11EdgeS003G027082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G027082P03AtanP5 := by
  have hBridge1 : q11EdgeS003G027082P03AtanP5 = N3.frac (468024484671894399549688440785594923990199510622009658294798805846907694617761622569237984446884752401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_51de06d881597ec9
  have hBridge2 : q11EdgeS003G027082P03AtanP4 = N3.frac (2168776800877539335364196018933010747229074251955614352854852628011696181794509121) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_205e30f673c170a8
  have hBridge3 : q11EdgeS003G027082P03AtanDown = N3.frac (-14690171209) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14690171209 : Int) * (-14690171209 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (215801130149732521681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G027082P03AtanDown * q11EdgeS003G027082P03AtanDown) = N3.frac (215801130149732521681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P03AtanDown ^ 2) = (q11EdgeS003G027082P03AtanDown * q11EdgeS003G027082P03AtanDown) := pow_two q11EdgeS003G027082P03AtanDown
  have hBridge10 : (q11EdgeS003G027082P03AtanDown ^ 2) = N3.frac (215801130149732521681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2168776800877539335364196018933010747229074251955614352854852628011696181794509121 : Int) * (215801130149732521681 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (468024484671894399549688440785594923990199510622009658294798805846907694617761622569237984446884752401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082P03AtanP4 * (q11EdgeS003G027082P03AtanDown ^ 2)) = N3.frac (468024484671894399549688440785594923990199510622009658294798805846907694617761622569237984446884752401) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (468024484671894399549688440785594923990199510622009658294798805846907694617761622569237984446884752401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (468024484671894399549688440785594923990199510622009658294798805846907694617761622569237984446884752401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082P03AtanP4 * (q11EdgeS003G027082P03AtanDown ^ 2)) = q11EdgeS003G027082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P03AtanDown ^ 2) 4 q11EdgeS003G027082P03AtanP4 q11EdgeS003G027082P03AtanP5 q11EdgeS003G027082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b515331fe2581bea : q11EdgeS003G027082P03AtanP6 = N3.frac (101000212729940976961867537021385673416073339946522782386657106380830651190212892172234779441598319977747925111791049306081) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G027082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P03AtanP6_exact : (q11EdgeS003G027082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G027082P03AtanP6 := by
  have hBridge1 : q11EdgeS003G027082P03AtanP6 = N3.frac (101000212729940976961867537021385673416073339946522782386657106380830651190212892172234779441598319977747925111791049306081) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b515331fe2581bea
  have hBridge2 : q11EdgeS003G027082P03AtanP5 = N3.frac (468024484671894399549688440785594923990199510622009658294798805846907694617761622569237984446884752401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_51de06d881597ec9
  have hBridge3 : q11EdgeS003G027082P03AtanDown = N3.frac (-14690171209) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14690171209 : Int) * (-14690171209 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (215801130149732521681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G027082P03AtanDown * q11EdgeS003G027082P03AtanDown) = N3.frac (215801130149732521681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082P03AtanDown ^ 2) = (q11EdgeS003G027082P03AtanDown * q11EdgeS003G027082P03AtanDown) := pow_two q11EdgeS003G027082P03AtanDown
  have hBridge10 : (q11EdgeS003G027082P03AtanDown ^ 2) = N3.frac (215801130149732521681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (468024484671894399549688440785594923990199510622009658294798805846907694617761622569237984446884752401 : Int) * (215801130149732521681 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (101000212729940976961867537021385673416073339946522782386657106380830651190212892172234779441598319977747925111791049306081 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082P03AtanP5 * (q11EdgeS003G027082P03AtanDown ^ 2)) = N3.frac (101000212729940976961867537021385673416073339946522782386657106380830651190212892172234779441598319977747925111791049306081) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (101000212729940976961867537021385673416073339946522782386657106380830651190212892172234779441598319977747925111791049306081 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (101000212729940976961867537021385673416073339946522782386657106380830651190212892172234779441598319977747925111791049306081 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082P03AtanP5 * (q11EdgeS003G027082P03AtanDown ^ 2)) = q11EdgeS003G027082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082P03AtanDown ^ 2) 5 q11EdgeS003G027082P03AtanP5 q11EdgeS003G027082P03AtanP6 q11EdgeS003G027082P03AtanP5_exact hBridge19
def q11EdgeS003G027082P03AtanSeries : QI := ⟨((-72029441185275554483953127144390404097235171772549106598924846647431521980925811823517500454082204007736533753895739105970513725183998512905183634448764743 : Rat) / (6435 * 2 ^ 507)), ((-72029441182823350878811962570556628235924397886546193810175058310679465646840057382564715326995350251784806055017980669190354818945201418132396822852743353 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS003G027082P03AtanShifted : QI := ⟨((56122636019993796850474446941978011371644729785156225197107911902393802054488535097850842589713723849535261775408341871385745788700849918143185858018809433955113373071721 : Rat) / (613689422607421875 * 2 ^ 507)), ((56122636020227657210670905503461162247908892045685631413552441986786498391777291402505882577080596487349233439662698246994594703248119210340463971511722789887380684474007 : Rat) / (613689422607421875 * 2 ^ 507))⟩
def q11EdgeS003G027082P03AtanPositive : QI := ⟨((347779655038305004096056365490285323119861629960660744107649119234485424637392310519379684312217104257047335094061023404969502943580356225748817766396601431364797742774633 : Rat) / (613689422607421875 * 2 ^ 507)), ((347779655038538864457538484974730612236697989224308167935453151977953262693450902026286837396499509167851653623801048313980814981440665621519357174193272874717607600260759 : Rat) / (613689422607421875 * 2 ^ 507))⟩
def q11EdgeS003G027082P03AtanValue : QI := ⟨((371781322537 : Rat) / 274877906944), ((743562645075 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_60f501d547e92b5b : q11EdgeS003G027082P03AtanSeries.lo = N3.frac (-72029441185275554483953127144390404097235171772549106598924846647431521980925811823517500454082204007736533753895739105970513725183998512905183634448764743) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G027082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2bb11c4bea1cf5af : q11EdgeS003G027082P03AtanSeries.hi = N3.frac (-72029441182823350878811962570556628235924397886546193810175058310679465646840057382564715326995350251784806055017980669190354818945201418132396822852743353) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G027082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P03AtanSeries_exact : atser q11EdgeS003G027082P03AtanRatio = q11EdgeS003G027082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G027082P03AtanRatio q11EdgeS003G027082P03AtanDown q11EdgeS003G027082P03AtanUp q11EdgeS003G027082P03AtanH0 q11EdgeS003G027082P03AtanP6 q11EdgeS003G027082P03AtanSeries
    q11EdgeS003G027082P03AtanDown_exact q11EdgeS003G027082P03AtanUp_exact q11EdgeS003G027082P03AtanH0_exact q11EdgeS003G027082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082P03AtanDown = N3.frac (-14690171209) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G027082P03AtanUp = N3.frac (-29380342417) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G027082P03AtanH0 = N3.frac (1247958587858353455397781480029884555838418380297195219195653759028065149751964233624151939926906846641699613077383299331) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_616320b91cdca7d1
  have hBridge7 : q11EdgeS003G027082P03AtanP6 = N3.frac (101000212729940976961867537021385673416073339946522782386657106380830651190212892172234779441598319977747925111791049306081) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b515331fe2581bea
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-14690171209 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14690171208 rfl
  have hBridge11 : q11EdgeS003G027082P03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (-14690171209 : Int) * (1247958587858353455397781480029884555838418380297195219195653759028065149751964233624151939926906846641699613077383299331 : Int) * (((495 * 2 ^ 429 : Nat) : Int) : Int) = (-18332725317381080900630155140408418561771286546338270072480436988806706485862578475983266554955744522960873994855816032889685161179 : Int) * 549755813888 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G027082P03AtanDown * q11EdgeS003G027082P03AtanH0) = N3.frac (-18332725317381080900630155140408418561771286546338270072480436988806706485862578475983266554955744522960873994855816032889685161179) (((495 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G027082P03AtanDown) = N3.frac (14690171209) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-14690171209) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (14690171209 : Int) * (101000212729940976961867537021385673416073339946522782386657106380830651190212892172234779441598319977747925111791049306081 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1483710417148254232034558783223301436901877256314878577479042529910928621619187011169184826141432737079882090136720978940090534821929 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G027082P03AtanDown) * q11EdgeS003G027082P03AtanP6) = N3.frac (1483710417148254232034558783223301436901877256314878577479042529910928621619187011169184826141432737079882090136720978940090534821929) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1483710417148254232034558783223301436901877256314878577479042529910928621619187011169184826141432737079882090136720978940090534821929 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1483710417148254232034558783223301436901877256314878577479042529910928621619187011169184826141432737079882090136720978940090534821929 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G027082P03AtanDown) * q11EdgeS003G027082P03AtanP6) / (13 : Rat)) = N3.frac (1483710417148254232034558783223301436901877256314878577479042529910928621619187011169184826141432737079882090136720978940090534821929) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt33 : ((-18332725317381080900630155140408418561771286546338270072480436988806706485862578475983266554955744522960873994855816032889685161179 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1483710417148254232034558783223301436901877256314878577479042529910928621619187011169184826141432737079882090136720978940090534821929 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (-72029441185275554483953127144390404097235171772549106598924846647431521980925811823517500454082204007736533753895739105970513725183998512905183634448764743 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G027082P03AtanDown * q11EdgeS003G027082P03AtanH0) - (((-q11EdgeS003G027082P03AtanDown) * q11EdgeS003G027082P03AtanP6) / (13 : Rat))) = N3.frac (-72029441185275554483953127144390404097235171772549106598924846647431521980925811823517500454082204007736533753895739105970513725183998512905183634448764743) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt38 : ((-18332725317381080900630155140408418561771286546338270072480436988806706485862578475983266554955744522960873994855816032889685161179 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1483710417148254232034558783223301436901877256314878577479042529910928621619187011169184826141432737079882090136720978940090534821929 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (-72029441185275554482484253831413632407520958577158038176391988163679792189221559718905681118679208866679040776015720696261430455948644743754494004975055033 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G027082P03AtanDown * q11EdgeS003G027082P03AtanH0) + (((-q11EdgeS003G027082P03AtanDown) * q11EdgeS003G027082P03AtanP6) / (13 : Rat))) = N3.frac (-72029441185275554482484253831413632407520958577158038176391988163679792189221559718905681118679208866679040776015720696261430455948644743754494004975055033) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-29380342417 : Int) * 549755813888 - (-14690171209 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS003G027082P03AtanUp - q11EdgeS003G027082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt48 : ((-72029441185275554482484253831413632407520958577158038176391988163679792189221559718905681118679208866679040776015720696261430455948644743754494004975055033 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 507 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (-72029441182823350878811962570556628235924397886546193810175058310679465646840057382564715326995350251784806055017980669190354818945201418132396822852743353 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G027082P03AtanDown * q11EdgeS003G027082P03AtanH0) + (((-q11EdgeS003G027082P03AtanDown) * q11EdgeS003G027082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G027082P03AtanUp - q11EdgeS003G027082P03AtanDown)) = N3.frac (-72029441182823350878811962570556628235924397886546193810175058310679465646840057382564715326995350251784806055017980669190354818945201418132396822852743353) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G027082P03AtanSeries.lo = N3.frac (-72029441185275554483953127144390404097235171772549106598924846647431521980925811823517500454082204007736533753895739105970513725183998512905183634448764743) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_60f501d547e92b5b
  have hBridge53 : q11EdgeS003G027082P03AtanSeries.hi = N3.frac (-72029441182823350878811962570556628235924397886546193810175058310679465646840057382564715326995350251784806055017980669190354818945201418132396822852743353) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2bb11c4bea1cf5af
  have hInt54 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt56 : (-72029441185275554483953127144390404097235171772549106598924846647431521980925811823517500454082204007736533753895739105970513725183998512905183634448764743 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (-72029441185275554483953127144390404097235171772549106598924846647431521980925811823517500454082204007736533753895739105970513725183998512905183634448764743 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G027082P03AtanDown * q11EdgeS003G027082P03AtanH0) - (((-q11EdgeS003G027082P03AtanDown) * q11EdgeS003G027082P03AtanP6) / (13 : Rat))) = q11EdgeS003G027082P03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt60 : (-72029441182823350878811962570556628235924397886546193810175058310679465646840057382564715326995350251784806055017980669190354818945201418132396822852743353 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (-72029441182823350878811962570556628235924397886546193810175058310679465646840057382564715326995350251784806055017980669190354818945201418132396822852743353 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G027082P03AtanDown * q11EdgeS003G027082P03AtanH0) + (((-q11EdgeS003G027082P03AtanDown) * q11EdgeS003G027082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G027082P03AtanUp - q11EdgeS003G027082P03AtanDown)) = q11EdgeS003G027082P03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_da79a94f30c56c1e : q11EdgeS003G027082P03AtanShifted.lo = N3.frac (56122636019993796850474446941978011371644729785156225197107911902393802054488535097850842589713723849535261775408341871385745788700849918143185858018809433955113373071721) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G027082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6ce1e43d23c906ea : q11EdgeS003G027082P03AtanShifted.hi = N3.frac (56122636020227657210670905503461162247908892045685631413552441986786498391777291402505882577080596487349233439662698246994594703248119210340463971511722789887380684474007) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G027082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P03AtanShifted_exact : atanS q11EdgeS003G027082P03AtanReduced = q11EdgeS003G027082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G027082P03AtanReduced q11EdgeS003G027082P03AtanRatio q11EdgeS003G027082P03AtanIndex q11EdgeS003G027082P03AtanSeries q11EdgeS003G027082P03AtanShifted
    q11EdgeS003G027082P03AtanIndex_exact q11EdgeS003G027082P03AtanRatio_exact q11EdgeS003G027082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G027082P03AtanSeries.lo = N3.frac (-72029441185275554483953127144390404097235171772549106598924846647431521980925811823517500454082204007736533753895739105970513725183998512905183634448764743) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_60f501d547e92b5b
  have hBridge9 : q11EdgeS003G027082P03AtanSeries.hi = N3.frac (-72029441182823350878811962570556628235924397886546193810175058310679465646840057382564715326995350251784806055017980669190354818945201418132396822852743353) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2bb11c4bea1cf5af
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (-72029441185275554483953127144390404097235171772549106598924846647431521980925811823517500454082204007736533753895739105970513725183998512905183634448764743 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (56122636019993796850474446941978011371644729785156225197107911902393802054488535097850842589713723849535261775408341871385745788700849918143185858018809433955113373071721 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G027082P03AtanSeries.lo) = N3.frac (56122636019993796850474446941978011371644729785156225197107911902393802054488535097850842589713723849535261775408341871385745788700849918143185858018809433955113373071721) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (-72029441182823350878811962570556628235924397886546193810175058310679465646840057382564715326995350251784806055017980669190354818945201418132396822852743353 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (56122636020227657210670905503461162247908892045685631413552441986786498391777291402505882577080596487349233439662698246994594703248119210340463971511722789887380684474007 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G027082P03AtanSeries.hi) = N3.frac (56122636020227657210670905503461162247908892045685631413552441986786498391777291402505882577080596487349233439662698246994594703248119210340463971511722789887380684474007) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G027082P03AtanShifted.lo = N3.frac (56122636019993796850474446941978011371644729785156225197107911902393802054488535097850842589713723849535261775408341871385745788700849918143185858018809433955113373071721) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_da79a94f30c56c1e
  have hBridge21 : q11EdgeS003G027082P03AtanShifted.hi = N3.frac (56122636020227657210670905503461162247908892045685631413552441986786498391777291402505882577080596487349233439662698246994594703248119210340463971511722789887380684474007) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6ce1e43d23c906ea
  have hInt22 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (56122636019993796850474446941978011371644729785156225197107911902393802054488535097850842589713723849535261775408341871385745788700849918143185858018809433955113373071721 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (56122636019993796850474446941978011371644729785156225197107911902393802054488535097850842589713723849535261775408341871385745788700849918143185858018809433955113373071721 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G027082P03AtanSeries.lo) = q11EdgeS003G027082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (56122636020227657210670905503461162247908892045685631413552441986786498391777291402505882577080596487349233439662698246994594703248119210340463971511722789887380684474007 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (56122636020227657210670905503461162247908892045685631413552441986786498391777291402505882577080596487349233439662698246994594703248119210340463971511722789887380684474007 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G027082P03AtanSeries.hi) = q11EdgeS003G027082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G027082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_9d792ad16909f4a2 : q11EdgeS003G027082P03AtanPositive.lo = N3.frac (347779655038305004096056365490285323119861629960660744107649119234485424637392310519379684312217104257047335094061023404969502943580356225748817766396601431364797742774633) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G027082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f9ef50cbee779031 : q11EdgeS003G027082P03AtanPositive.hi = N3.frac (347779655038538864457538484974730612236697989224308167935453151977953262693450902026286837396499509167851653623801048313980814981440665621519357174193272874717607600260759) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G027082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082P03AtanPositive_exact : atanP q11EdgeS003G027082P03AtanMagnitude = q11EdgeS003G027082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G027082P03AtanMagnitude q11EdgeS003G027082P03AtanReduced q11EdgeS003G027082P03AtanShifted q11EdgeS003G027082P03AtanPositive
    q11EdgeS003G027082P03AtanReduced_exact q11EdgeS003G027082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082P03AtanMagnitude = N3.frac (54965697378995151) (12191230062500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12191230062500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12191230062499999 rfl
  have hInt7 : (1 : Int) * 12191230062500000 < (54965697378995151 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42774467316495150 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G027082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G027082P03AtanShifted.lo = N3.frac (56122636019993796850474446941978011371644729785156225197107911902393802054488535097850842589713723849535261775408341871385745788700849918143185858018809433955113373071721) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_da79a94f30c56c1e
  have hBridge24 : q11EdgeS003G027082P03AtanShifted.hi = N3.frac (56122636020227657210670905503461162247908892045685631413552441986786498391777291402505882577080596487349233439662698246994594703248119210340463971511722789887380684474007) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6ce1e43d23c906ea
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) - (56122636020227657210670905503461162247908892045685631413552441986786498391777291402505882577080596487349233439662698246994594703248119210340463971511722789887380684474007 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (347779655038305004096056365490285323119861629960660744107649119234485424637392310519379684312217104257047335094061023404969502943580356225748817766396601431364797742774633 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G027082P03AtanShifted.hi) = N3.frac (347779655038305004096056365490285323119861629960660744107649119234485424637392310519379684312217104257047335094061023404969502943580356225748817766396601431364797742774633) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) - (56122636019993796850474446941978011371644729785156225197107911902393802054488535097850842589713723849535261775408341871385745788700849918143185858018809433955113373071721 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (347779655038538864457538484974730612236697989224308167935453151977953262693450902026286837396499509167851653623801048313980814981440665621519357174193272874717607600260759 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G027082P03AtanShifted.lo) = N3.frac (347779655038538864457538484974730612236697989224308167935453151977953262693450902026286837396499509167851653623801048313980814981440665621519357174193272874717607600260759) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G027082P03AtanPositive.lo = N3.frac (347779655038305004096056365490285323119861629960660744107649119234485424637392310519379684312217104257047335094061023404969502943580356225748817766396601431364797742774633) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9d792ad16909f4a2
  have hBridge46 : q11EdgeS003G027082P03AtanPositive.hi = N3.frac (347779655038538864457538484974730612236697989224308167935453151977953262693450902026286837396499509167851653623801048313980814981440665621519357174193272874717607600260759) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f9ef50cbee779031
  have hInt47 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (347779655038305004096056365490285323119861629960660744107649119234485424637392310519379684312217104257047335094061023404969502943580356225748817766396601431364797742774633 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (347779655038305004096056365490285323119861629960660744107649119234485424637392310519379684312217104257047335094061023404969502943580356225748817766396601431364797742774633 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G027082P03AtanShifted.hi) = q11EdgeS003G027082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (347779655038538864457538484974730612236697989224308167935453151977953262693450902026286837396499509167851653623801048313980814981440665621519357174193272874717607600260759 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (347779655038538864457538484974730612236697989224308167935453151977953262693450902026286837396499509167851653623801048313980814981440665621519357174193272874717607600260759 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G027082P03AtanShifted.lo) = q11EdgeS003G027082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G027082P03AtanValue_exact : atanI q11EdgeS003G027082P03AtanArgument = q11EdgeS003G027082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G027082P03AtanArgument q11EdgeS003G027082P03AtanMagnitude q11EdgeS003G027082P03AtanPositive q11EdgeS003G027082P03AtanValue
    q11EdgeS003G027082P03AtanMagnitude_exact q11EdgeS003G027082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082P03AtanArgument = N3.frac (54965697378995151) (12191230062500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12191230062500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12191230062499999 rfl
  have hInt7 : (0 : Int) * 12191230062500000 ≤ (54965697378995151 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54965697378995151 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G027082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G027082P03AtanPositive.lo = N3.frac (347779655038305004096056365490285323119861629960660744107649119234485424637392310519379684312217104257047335094061023404969502943580356225748817766396601431364797742774633) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9d792ad16909f4a2
  have hBridge10 : q11EdgeS003G027082P03AtanPositive.hi = N3.frac (347779655038538864457538484974730612236697989224308167935453151977953262693450902026286837396499509167851653623801048313980814981440665621519357174193272874717607600260759) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f9ef50cbee779031
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1487125290148 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) ≤ (347779655038305004096056365490285323119861629960660744107649119234485424637392310519379684312217104257047335094061023404969502943580356225748817766396601431364797742774633 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 139433359738343121730407742286328991111134826342565106298189817481438831343299504203410370796894145798952502605217455914807882815841798736471526992536307423147272551006208 rfl
  have hInt13 : (347779655038305004096056365490285323119861629960660744107649119234485424637392310519379684312217104257047335094061023404969502943580356225748817766396601431364797742774633 : Int) * 1099511627776 < ((1487125290148 : Int)+1) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 117698824854084526384031658337274531160765705472463237455777222968983788039806950394659002300239560881540122057390564799844376044909818747636982224231692576852727448993791 rfl
  have hBridge14 : (rdn q11EdgeS003G027082P03AtanPositive.lo) = N3.frac (1487125290148) 1099511627776 := root129_rdn_cert (1487125290148 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1487125290150 : Int)-1) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) < (347779655038538864457538484974730612236697989224308167935453151977953262693450902026286837396499509167851653623801048313980814981440665621519357174193272874717607600260759 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 139433361871404439876934090930408290233750010385317531851748429151557698549525684602706942054152795163313731748423424745408147801742975304436302091271648891136250147241983 rfl
  have hInt17 : (347779655038538864457538484974730612236697989224308167935453151977953262693450902026286837396499509167851653623801048313980814981440665621519357174193272874717607600260759 : Int) * 1099511627776 ≤ (1487125290150 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 117698822721023208237505309693195232038150521429710811902218611298864920833580769995362431042980911517178892914184595969244111059008642179672207125496351108863749852758016 rfl
  have hBridge18 : (rup q11EdgeS003G027082P03AtanPositive.hi) = N3.frac (1487125290150) 1099511627776 := root129_rup_cert (1487125290150 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G027082P03AtanValue.lo = N3.frac (371781322537) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G027082P03AtanValue.hi = N3.frac (743562645075) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1487125290148 : Int) * 274877906944 = (371781322537 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G027082P03AtanPositive.lo) = q11EdgeS003G027082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1487125290150 : Int) * 549755813888 = (743562645075 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G027082P03AtanPositive.hi) = q11EdgeS003G027082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G027082P03 : EV := ⟨⟨((-131482004391 : Rat) / 549755813888), ((-262964008763 : Rat) / 1099511627776)⟩, ⟨((1231656217595 : Rat) / 2199023255552), ((1231656217615 : Rat) / 2199023255552)⟩, ⟨((371781322537 : Rat) / 274877906944), ((743562645075 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G027082P03AtU_exact : edge q11EdgeS003G027082P03U q11EdgeS003G027082Y = q11EdgeS003G027082P03 := by
  refine q11Edge082_exact q11EdgeS003G027082P03U q11EdgeS003G027082Y q11EdgeS003G027082P03LogArgument q11EdgeS003G027082P03AtanArgument q11EdgeS003G027082P03LogValue q11EdgeS003G027082P03AtanValue q11EdgeS003G027082P03
    q11EdgeS003G027082P03LogArgument_exact q11EdgeS003G027082P03AtanArgument_exact q11EdgeS003G027082P03LogValue_exact q11EdgeS003G027082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082P03U = N3.frac (54965697378995151) (32156930625651250) := rfl
  have hBridge5 : q11EdgeS003G027082Y = N3.frac (9752984050000) (25725544500521) := rfl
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
  have hInt17 : 0 < (32156930625651250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32156930625651249 rfl
  have hInt18 : (0 : Int) * 32156930625651250 ≤ (54965697378995151 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54965697378995151 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G027082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (25725544500521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25725544500520 rfl
  have hInt22 : (0 : Int) * 25725544500521 ≤ (9752984050000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9752984050000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G027082P03LogValue.lo = N3.frac (1231656217595) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G027082P03LogValue.hi = N3.frac (1231656217615) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1231656217595 : Int) * (2199023255552 : Int) = (1231656217595 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P03LogValue.lo) = N3.frac (1231656217595) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1231656217615 : Int) * (2199023255552 : Int) = (1231656217615 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P03LogValue.hi) = N3.frac (1231656217615) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G027082P03AtanValue.lo = N3.frac (371781322537) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G027082P03AtanValue.hi = N3.frac (743562645075) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1231656217595 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-967367037957 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P03LogValue.lo) - (1 : Rat)) = N3.frac (-967367037957) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (32156930625651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (70713838272979423975178240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (54965697378995151 : Int) * (-967367037957 : Int) * (70713838272979423975178240000 : Int) = (-53172003862759377651935946507 : Int) * 32156930625651250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G027082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P03LogValue.lo) - (1 : Rat))) = N3.frac (-53172003862759377651935946507) (70713838272979423975178240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (25725544500521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (441961489206121399844864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9752984050000 : Int) * (371781322537 : Int) * (441961489206121399844864 : Int) = (226623581799454158428125 : Int) * 25725544500521 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G027082Y * q11EdgeS003G027082P03AtanValue.lo) = N3.frac (226623581799454158428125) (441961489206121399844864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (70713838272979423975178240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (441961489206121399844864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (70713838272979423975178240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-53172003862759377651935946507 : Int) * 441961489206121399844864 + (226623581799454158428125 : Int) * 70713838272979423975178240000) * (70713838272979423975178240000 : Int) = (-16912230774846712303435946507 : Int) * 70713838272979423975178240000 * 441961489206121399844864 := rfl
  have hBridge57 : ((q11EdgeS003G027082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082P03AtanValue.lo)) = N3.frac (-16912230774846712303435946507) (70713838272979423975178240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1231656217615 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-967367037937 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P03LogValue.hi) - (1 : Rat)) = N3.frac (-967367037937) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (32156930625651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (70713838272979423975178240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (54965697378995151 : Int) * (-967367037937 : Int) * (70713838272979423975178240000 : Int) = (-53172003861660063704356043487 : Int) * 32156930625651250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G027082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P03LogValue.hi) - (1 : Rat))) = N3.frac (-53172003861660063704356043487) (70713838272979423975178240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (25725544500521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (883922978412242799689728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (9752984050000 : Int) * (743562645075 : Int) * (883922978412242799689728 : Int) = (453247163599517878359375 : Int) * 25725544500521 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G027082Y * q11EdgeS003G027082P03AtanValue.hi) = N3.frac (453247163599517878359375) (883922978412242799689728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (70713838272979423975178240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (883922978412242799689728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (70713838272979423975178240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-53172003861660063704356043487 : Int) * 883922978412242799689728 + (453247163599517878359375 : Int) * 70713838272979423975178240000) * (70713838272979423975178240000 : Int) = (-16912230773698633435606043487 : Int) * 70713838272979423975178240000 * 883922978412242799689728 := rfl
  have hBridge77 : ((q11EdgeS003G027082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082P03AtanValue.hi)) = N3.frac (-16912230773698633435606043487) (70713838272979423975178240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (70713838272979423975178240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-262964008782 : Int) * 70713838272979423975178240000 ≤ (-16912230774846712303435946507 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49618557881248071712472301568 rfl
  have hInt80 : (-16912230774846712303435946507 : Int) * 1099511627776 < ((-262964008782 : Int)+1) * 70713838272979423975178240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21095280391731352262705938431 rfl
  have hBridge81 : (rdn ((q11EdgeS003G027082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082P03AtanValue.lo))) = N3.frac (-262964008782) 1099511627776 := root129_rdn_cert (-262964008782 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (70713838272979423975178240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-262964008763 : Int)-1) * 70713838272979423975178240000 < (-16912230773698633435606043487 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39095533750502270367682265087 rfl
  have hInt84 : (-16912230773698633435606043487 : Int) * 1099511627776 ≤ (-262964008763 : Int) * 70713838272979423975178240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31618304522477153607495974912 rfl
  have hBridge85 : (rup ((q11EdgeS003G027082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082P03AtanValue.hi))) = N3.frac (-262964008763) 1099511627776 := root129_rup_cert (-262964008763 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G027082P03.g.lo = N3.frac (-131482004391) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-262964008782 : Int) * 549755813888 = (-131482004391 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G027082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082P03AtanValue.lo))) = q11EdgeS003G027082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G027082P03.g.hi = N3.frac (-262964008763) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-262964008763 : Int) * 1099511627776 = (-262964008763 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G027082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082P03AtanValue.hi))) = q11EdgeS003G027082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G027082P03.l.lo = N3.frac (1231656217595) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1231656217595 : Int) * 2199023255552 = (1231656217595 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P03LogValue.lo) = q11EdgeS003G027082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G027082P03.l.hi = N3.frac (1231656217615) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1231656217615 : Int) * 2199023255552 = (1231656217615 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082P03LogValue.hi) = q11EdgeS003G027082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G027082P03.a.lo = N3.frac (371781322537) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (371781322537 : Int) * 274877906944 = (371781322537 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G027082P03AtanValue.lo = q11EdgeS003G027082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G027082P03.a.hi = N3.frac (743562645075) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (743562645075 : Int) * 549755813888 = (743562645075 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G027082P03AtanValue.hi = q11EdgeS003G027082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G027082P03_exact : edge (q11EdgeS003G027082X - pinnedEdge 3) q11EdgeS003G027082Y = q11EdgeS003G027082P03 := by
  rw [q11EdgeS003G027082P03U_exact]
  exact q11EdgeS003G027082P03AtU_exact

end Li2Lean.P0.Q11Data
end
