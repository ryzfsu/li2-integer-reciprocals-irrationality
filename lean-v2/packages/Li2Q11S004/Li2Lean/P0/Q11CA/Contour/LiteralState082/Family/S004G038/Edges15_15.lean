/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G038.Coordinates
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
def q11EdgeS004G038082E2U : Rat := ((-95896923617435416519 : Rat) / 282400206314498845000)
def q11EdgeS004G038082E2LogArgument : Rat := ((95619204346060921184917435645991018077361 : Rat) / 79749876526471513328433663506334025000000)
def q11EdgeS004G038082E2AtanArgument : Rat := ((-95896923617435416519 : Rat) / 293977863770000000000)
theorem q11EdgeS004G038082E2U_exact : q11EdgeS004G038082X - 2 = q11EdgeS004G038082E2U := by
  have hBridge1 : q11EdgeS004G038082X = N3.frac (468903489011562273481) (282400206314498845000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((468903489011562273481 : Int) * 1 - (2 : Int) * 282400206314498845000) * (282400206314498845000 : Int) = (-95896923617435416519 : Int) * 282400206314498845000 * 1 := rfl
  have hBridge7 : (q11EdgeS004G038082X - (2 : Rat)) = N3.frac (-95896923617435416519) (282400206314498845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G038082E2U = N3.frac (-95896923617435416519) (282400206314498845000) := rfl
  have hInt9 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (-95896923617435416519 : Int) * 282400206314498845000 = (-95896923617435416519 : Int) * 282400206314498845000 := rfl
  have hBridge12 : (q11EdgeS004G038082X - (2 : Rat)) = q11EdgeS004G038082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G038082E2LogArgument_exact : q11EdgeS004G038082E2U ^ 2 + q11EdgeS004G038082Y ^ 2 = q11EdgeS004G038082E2LogArgument := by
  have hBridge1 : q11EdgeS004G038082E2U = N3.frac (-95896923617435416519) (282400206314498845000) := rfl
  have hInt2 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-95896923617435416519 : Int) * (-95896923617435416519 : Int) * (79749876526471513328433663506334025000000 : Int) = (9196219959288242572017435645991018077361 : Int) * 282400206314498845000 * 282400206314498845000 := rfl
  have hBridge6 : (q11EdgeS004G038082E2U * q11EdgeS004G038082E2U) = N3.frac (9196219959288242572017435645991018077361) (79749876526471513328433663506334025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082E2U ^ 2) = (q11EdgeS004G038082E2U * q11EdgeS004G038082E2U) := pow_two q11EdgeS004G038082E2U
  have hBridge8 : (q11EdgeS004G038082E2U ^ 2) = N3.frac (9196219959288242572017435645991018077361) (79749876526471513328433663506334025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082Y = N3.frac (58795572754000000) (56480041262899769) := rfl
  have hInt10 : (56480041262899769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (56480041262899769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3189995061058860533137346540253361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58795572754000000 : Int) * (58795572754000000 : Int) * (3189995061058860533137346540253361 : Int) = (3456919375470907144516000000000000 : Int) * 56480041262899769 * 56480041262899769 := rfl
  have hBridge14 : (q11EdgeS004G038082Y * q11EdgeS004G038082Y) = N3.frac (3456919375470907144516000000000000) (3189995061058860533137346540253361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G038082Y ^ 2) = (q11EdgeS004G038082Y * q11EdgeS004G038082Y) := pow_two q11EdgeS004G038082Y
  have hBridge16 : (q11EdgeS004G038082Y ^ 2) = N3.frac (3456919375470907144516000000000000) (3189995061058860533137346540253361) := hBridge15.trans hBridge14
  have hInt17 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3189995061058860533137346540253361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((9196219959288242572017435645991018077361 : Int) * 3189995061058860533137346540253361 + (3456919375470907144516000000000000 : Int) * 79749876526471513328433663506334025000000) * (79749876526471513328433663506334025000000 : Int) = (95619204346060921184917435645991018077361 : Int) * 79749876526471513328433663506334025000000 * 3189995061058860533137346540253361 := rfl
  have hBridge21 : ((q11EdgeS004G038082E2U ^ 2) + (q11EdgeS004G038082Y ^ 2)) = N3.frac (95619204346060921184917435645991018077361) (79749876526471513328433663506334025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G038082E2LogArgument = N3.frac (95619204346060921184917435645991018077361) (79749876526471513328433663506334025000000) := rfl
  have hInt23 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (95619204346060921184917435645991018077361 : Int) * 79749876526471513328433663506334025000000 = (95619204346060921184917435645991018077361 : Int) * 79749876526471513328433663506334025000000 := rfl
  have hBridge26 : ((q11EdgeS004G038082E2U ^ 2) + (q11EdgeS004G038082Y ^ 2)) = q11EdgeS004G038082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G038082E2AtanArgument_exact : q11EdgeS004G038082E2U / q11EdgeS004G038082Y = q11EdgeS004G038082E2AtanArgument := by
  have hBridge1 : q11EdgeS004G038082E2U = N3.frac (-95896923617435416519) (282400206314498845000) := rfl
  have hBridge2 : q11EdgeS004G038082Y = N3.frac (58795572754000000) (56480041262899769) := rfl
  have hInt3 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (56480041262899769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (58795572754000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-95896923617435416519 : Int) * 56480041262899769 * (293977863770000000000 : Int) = (-95896923617435416519 : Int) * 282400206314498845000 * (58795572754000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G038082E2U / q11EdgeS004G038082Y) = N3.frac (-95896923617435416519) (293977863770000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G038082E2AtanArgument = N3.frac (-95896923617435416519) (293977863770000000000) := rfl
  have hInt10 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (-95896923617435416519 : Int) * 293977863770000000000 = (-95896923617435416519 : Int) * 293977863770000000000 := rfl
  have hBridge13 : (q11EdgeS004G038082E2U / q11EdgeS004G038082Y) = q11EdgeS004G038082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G038082E2LogK : Int := 0
def q11EdgeS004G038082E2LogDown : Rat := ((329575516591 : Rat) / 274877906944)
def q11EdgeS004G038082E2LogUp : Rat := ((1318302066365 : Rat) / 1099511627776)
def q11EdgeS004G038082E2LogY : Rat := ((54697609647 : Rat) / 604453423535)
theorem q11EdgeS004G038082E2LogK_exact : logRed q11EdgeS004G038082E2LogArgument = q11EdgeS004G038082E2LogK := by
  have hBridge1 : q11EdgeS004G038082E2LogArgument = N3.frac (95619204346060921184917435645991018077361) (79749876526471513328433663506334025000000) := rfl
  have hInt2 : (79749876526471513328433663506334025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-17705465477880924292931246831575625203759 : Int) * 95619204346060921184917435645991018077361 + (21228653827566349751230633909465439580402 : Int) * 79749876526471513328433663506334025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G038082E2LogArgument.num = (95619204346060921184917435645991018077361 : Int) ∧ q11EdgeS004G038082E2LogArgument.den = (79749876526471513328433663506334025000000 : Nat) := N3.canonical hInt2 (-17705465477880924292931246831575625203759) (21228653827566349751230633909465439580402) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 95619204346060921184917435645991018077361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (95619204346060921184917435645991018077361 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 95619204346060921184917435645991018077361 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 79749876526471513328433663506334025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (79749876526471513328433663506334025000000 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 79749876526471513328433663506334025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (159499753052943026656867327012668050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (95619204346060921184917435645991018077361 : Int) * 1 * (159499753052943026656867327012668050000000 : Int) = (95619204346060921184917435645991018077361 : Int) * 79749876526471513328433663506334025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G038082E2LogArgument / pow2z (1 : Int)) = N3.frac (95619204346060921184917435645991018077361) (159499753052943026656867327012668050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (159499753052943026656867327012668050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 159499753052943026656867327012668049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (95619204346060921184917435645991018077361 : Int) * 3 ≤ (4 : Int) * 159499753052943026656867327012668050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 351141399173589343072717001112699145767917 rfl
  have hBridge42 : (q11EdgeS004G038082E2LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (159499753052943026656867327012668050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 159499753052943026656867327012668049999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (95619204346060921184917435645991018077361 : Int) * 3 < (2 : Int) * 159499753052943026656867327012668050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32141893067703289758982347087363045767916 rfl
  have hBridge46 : (q11EdgeS004G038082E2LogArgument / pow2z (1 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 135 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G038082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G038082E2LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 95619204346060921184917435645991018077361 : Int) - (Nat.log2 79749876526471513328433663506334025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS004G038082E2LogArgument 1 he hBridge42 hBridge46
theorem q11EdgeS004G038082E2LogDown_exact : rdn (q11EdgeS004G038082E2LogArgument / pow2z q11EdgeS004G038082E2LogK) = q11EdgeS004G038082E2LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G038082E2LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G038082E2LogK]
  have hBridge8 : pow2z q11EdgeS004G038082E2LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082E2LogArgument = N3.frac (95619204346060921184917435645991018077361) (79749876526471513328433663506334025000000) := rfl
  have hInt10 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (95619204346060921184917435645991018077361 : Int) * 1 * (79749876526471513328433663506334025000000 : Int) = (95619204346060921184917435645991018077361 : Int) * 79749876526471513328433663506334025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082E2LogArgument / pow2z q11EdgeS004G038082E2LogK) = N3.frac (95619204346060921184917435645991018077361) (79749876526471513328433663506334025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (79749876526471513328433663506334025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1318302066364 : Int) * 79749876526471513328433663506334025000000 ≤ (95619204346060921184917435645991018077361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62162299034346371388507615013399904379136 rfl
  have hInt18 : (95619204346060921184917435645991018077361 : Int) * 1099511627776 < ((1318302066364 : Int)+1) * 79749876526471513328433663506334025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17587577492125141939926048492934120620863 rfl
  have hBridge19 : (rdn (q11EdgeS004G038082E2LogArgument / pow2z q11EdgeS004G038082E2LogK)) = N3.frac (1318302066364) 1099511627776 := root129_rdn_cert (1318302066364 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G038082E2LogDown = N3.frac (329575516591) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1318302066364 : Int) * 274877906944 = (329575516591 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G038082E2LogArgument / pow2z q11EdgeS004G038082E2LogK)) = q11EdgeS004G038082E2LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G038082E2LogUp_exact : rup (q11EdgeS004G038082E2LogArgument / pow2z q11EdgeS004G038082E2LogK) = q11EdgeS004G038082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G038082E2LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G038082E2LogK]
  have hBridge8 : pow2z q11EdgeS004G038082E2LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082E2LogArgument = N3.frac (95619204346060921184917435645991018077361) (79749876526471513328433663506334025000000) := rfl
  have hInt10 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (95619204346060921184917435645991018077361 : Int) * 1 * (79749876526471513328433663506334025000000 : Int) = (95619204346060921184917435645991018077361 : Int) * 79749876526471513328433663506334025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082E2LogArgument / pow2z q11EdgeS004G038082E2LogK) = N3.frac (95619204346060921184917435645991018077361) (79749876526471513328433663506334025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (79749876526471513328433663506334025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1318302066365 : Int)-1) * 79749876526471513328433663506334025000000 < (95619204346060921184917435645991018077361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62162299034346371388507615013399904379135 rfl
  have hInt18 : (95619204346060921184917435645991018077361 : Int) * 1099511627776 ≤ (1318302066365 : Int) * 79749876526471513328433663506334025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17587577492125141939926048492934120620864 rfl
  have hBridge19 : (rup (q11EdgeS004G038082E2LogArgument / pow2z q11EdgeS004G038082E2LogK)) = N3.frac (1318302066365) 1099511627776 := root129_rup_cert (1318302066365 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G038082E2LogUp = N3.frac (1318302066365) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1318302066365 : Int) * 1099511627776 = (1318302066365 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G038082E2LogArgument / pow2z q11EdgeS004G038082E2LogK)) = q11EdgeS004G038082E2LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G038082E2LogY_exact : logCoordinate q11EdgeS004G038082E2LogDown = q11EdgeS004G038082E2LogY := by
  have hBridge1 : q11EdgeS004G038082E2LogDown = N3.frac (329575516591) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((329575516591 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (54697609647 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS004G038082E2LogDown - (1 : Rat)) = N3.frac (54697609647) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((329575516591 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (604453423535 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS004G038082E2LogDown + (1 : Rat)) = N3.frac (604453423535) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (604453423535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (604453423535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (54697609647 : Int) * 274877906944 * (604453423535 : Int) = (54697609647 : Int) * 274877906944 * (604453423535 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G038082E2LogDown - (1 : Rat)) / (q11EdgeS004G038082E2LogDown + (1 : Rat))) = N3.frac (54697609647) (604453423535) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G038082E2LogDown = ((q11EdgeS004G038082E2LogDown - (1 : Rat)) / (q11EdgeS004G038082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G038082E2LogDown = N3.frac (54697609647) (604453423535) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G038082E2LogY = N3.frac (54697609647) (604453423535) := rfl
  have hInt23 : (604453423535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (604453423535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54697609647 : Int) * 604453423535 = (54697609647 : Int) * 604453423535 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G038082E2LogDown = q11EdgeS004G038082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G038082E2LogH0 : Rat := ((502699895309098370222449447386064642170357156602993582435445017092021032238129900501723441350876580275795316910659402268 : Rat) / 501324745736143989754693798851754418560013630603300844178710078317665352837312355732410012336616959350373450948955078125)
def q11EdgeS004G038082E2LogH1 : Rat := ((1378905481163920272576824836440728844351532440041621621525365100408378378945573360655590017199981 : Rat) / 4116372929888369163793868867071976473797549740940024936526010779627004428683393273793808527734375)
def q11EdgeS004G038082E2LogH2 : Rat := ((755521380837541551365973701869699722230870962572007379024327895365756128 : Rat) / 3755500078549430135519377467217181586185908364973603132517861950762078125)
def q11EdgeS004G038082E2LogH3 : Rat := ((1477813693544416100195388833391024797110364581367 : Rat) / 10278792335052538093833044022524126602845032298125)
def q11EdgeS004G038082E2LogH4 : Rat := ((4045929809964863298039956 : Rat) / 36171030181095027097726275)
def q11EdgeS004G038082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G038082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G038082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G038082E2LogP1 : Rat := ((2991828501095587464609 : Rat) / 365363941223182091896225)
def q11EdgeS004G038082E2LogP2 : Rat := ((8951037779967869602920207005608376827522881 : Rat) / 133490809546136858361468104188625020816169250625)
def q11EdgeS004G038082E2LogP3 : Rat := ((26779969944491246149274728813025270807130461189946160084725218529 : Rat) / 48772728292849742019732174898924436184232576168488352370361843516390625)
def q11EdgeS004G038082E2LogP4 : Rat := ((80121077338412127603705774827659010905449313464854520220829310152229615296630578540161 : Rat) / 17819796233282983393047051372605958761028353856883224833445934110939413111183520665774062890625)
def q11EdgeS004G038082E2LogP5 : Rat := ((239708522719545196093336191511254209664980851014279396711423072586551408289531066899181013391815834472662049 : Rat) / 6510710983586285581229789595477330111169008189653257716606624393735913673211848775745584575800220251303551311025390625)
def q11EdgeS004G038082E2LogP6 : Rat := ((717166790227854477361607272802312344998740229675309479901311354420227316559199726703142109506128770207083574667159934786804923841 : Rat) / 2378779025128145710558107399411026694021019806747621543873440422128231886591827659261312321484160518371303584684977921859416432503027587890625)
theorem q11EdgeS004G038082E2LogH6_exact : hsum (q11EdgeS004G038082E2LogY ^ 2) 6 0 = q11EdgeS004G038082E2LogH6 := by
  have hBridge1 : q11EdgeS004G038082E2LogY = N3.frac (54697609647) (604453423535) := rfl
  have hInt2 : (604453423535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (604453423535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (365363941223182091896225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54697609647 : Int) * (54697609647 : Int) * (365363941223182091896225 : Int) = (2991828501095587464609 : Int) * 604453423535 * 604453423535 := rfl
  have hBridge6 : (q11EdgeS004G038082E2LogY * q11EdgeS004G038082E2LogY) = N3.frac (2991828501095587464609) (365363941223182091896225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082E2LogY ^ 2) = (q11EdgeS004G038082E2LogY * q11EdgeS004G038082E2LogY) := pow_two q11EdgeS004G038082E2LogY
  have hBridge8 : (q11EdgeS004G038082E2LogY ^ 2) = N3.frac (2991828501095587464609) (365363941223182091896225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G038082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G038082E2LogH5_exact : hsum (q11EdgeS004G038082E2LogY ^ 2) 5 1 = q11EdgeS004G038082E2LogH5 := by
  have hBridge1 : q11EdgeS004G038082E2LogY = N3.frac (54697609647) (604453423535) := rfl
  have hInt2 : (604453423535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (604453423535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (365363941223182091896225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54697609647 : Int) * (54697609647 : Int) * (365363941223182091896225 : Int) = (2991828501095587464609 : Int) * 604453423535 * 604453423535 := rfl
  have hBridge6 : (q11EdgeS004G038082E2LogY * q11EdgeS004G038082E2LogY) = N3.frac (2991828501095587464609) (365363941223182091896225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082E2LogY ^ 2) = (q11EdgeS004G038082E2LogY * q11EdgeS004G038082E2LogY) := pow_two q11EdgeS004G038082E2LogY
  have hBridge8 : (q11EdgeS004G038082E2LogY ^ 2) = N3.frac (2991828501095587464609) (365363941223182091896225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (365363941223182091896225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2991828501095587464609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 365363941223182091896225 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G038082E2LogY ^ 2) * q11EdgeS004G038082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G038082E2LogY ^ 2) * q11EdgeS004G038082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G038082E2LogY ^ 2) * q11EdgeS004G038082E2LogH6)) = q11EdgeS004G038082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082E2LogY ^ 2) 5 0 q11EdgeS004G038082E2LogH6 q11EdgeS004G038082E2LogH5 q11EdgeS004G038082E2LogH6_exact hBridge32
theorem q11EdgeS004G038082E2LogH4_exact : hsum (q11EdgeS004G038082E2LogY ^ 2) 4 2 = q11EdgeS004G038082E2LogH4 := by
  have hBridge1 : q11EdgeS004G038082E2LogY = N3.frac (54697609647) (604453423535) := rfl
  have hInt2 : (604453423535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (604453423535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (365363941223182091896225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54697609647 : Int) * (54697609647 : Int) * (365363941223182091896225 : Int) = (2991828501095587464609 : Int) * 604453423535 * 604453423535 := rfl
  have hBridge6 : (q11EdgeS004G038082E2LogY * q11EdgeS004G038082E2LogY) = N3.frac (2991828501095587464609) (365363941223182091896225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082E2LogY ^ 2) = (q11EdgeS004G038082E2LogY * q11EdgeS004G038082E2LogY) := pow_two q11EdgeS004G038082E2LogY
  have hBridge8 : (q11EdgeS004G038082E2LogY ^ 2) = N3.frac (2991828501095587464609) (365363941223182091896225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082E2LogH4 = N3.frac (4045929809964863298039956) (36171030181095027097726275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (365363941223182091896225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4019003353455003010858475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2991828501095587464609 : Int) * (1 : Int) * (4019003353455003010858475 : Int) = (2991828501095587464609 : Int) * 365363941223182091896225 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G038082E2LogY ^ 2) * q11EdgeS004G038082E2LogH5) = N3.frac (2991828501095587464609) (4019003353455003010858475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4019003353455003010858475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (36171030181095027097726275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4019003353455003010858475 + (2991828501095587464609 : Int) * 9) * (36171030181095027097726275 : Int) = (4045929809964863298039956 : Int) * 9 * 4019003353455003010858475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G038082E2LogY ^ 2) * q11EdgeS004G038082E2LogH5)) = N3.frac (4045929809964863298039956) (36171030181095027097726275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (36171030181095027097726275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36171030181095027097726275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4045929809964863298039956 : Int) * 36171030181095027097726275 = (4045929809964863298039956 : Int) * 36171030181095027097726275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G038082E2LogY ^ 2) * q11EdgeS004G038082E2LogH5)) = q11EdgeS004G038082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082E2LogY ^ 2) 4 1 q11EdgeS004G038082E2LogH5 q11EdgeS004G038082E2LogH4 q11EdgeS004G038082E2LogH5_exact hBridge32
theorem q11EdgeS004G038082E2LogH3_exact : hsum (q11EdgeS004G038082E2LogY ^ 2) 3 3 = q11EdgeS004G038082E2LogH3 := by
  have hBridge1 : q11EdgeS004G038082E2LogY = N3.frac (54697609647) (604453423535) := rfl
  have hInt2 : (604453423535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (604453423535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (365363941223182091896225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54697609647 : Int) * (54697609647 : Int) * (365363941223182091896225 : Int) = (2991828501095587464609 : Int) * 604453423535 * 604453423535 := rfl
  have hBridge6 : (q11EdgeS004G038082E2LogY * q11EdgeS004G038082E2LogY) = N3.frac (2991828501095587464609) (365363941223182091896225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082E2LogY ^ 2) = (q11EdgeS004G038082E2LogY * q11EdgeS004G038082E2LogY) := pow_two q11EdgeS004G038082E2LogY
  have hBridge8 : (q11EdgeS004G038082E2LogY ^ 2) = N3.frac (2991828501095587464609) (365363941223182091896225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082E2LogH3 = N3.frac (1477813693544416100195388833391024797110364581367) (10278792335052538093833044022524126602845032298125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082E2LogH4 = N3.frac (4045929809964863298039956) (36171030181095027097726275) := rfl
  have hInt19 : (365363941223182091896225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (36171030181095027097726275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1468398905007505441976149146074875228977861756875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2991828501095587464609 : Int) * (4045929809964863298039956 : Int) * (1468398905007505441976149146074875228977861756875 : Int) = (1344969790987236888462812473735652590357546356 : Int) * 365363941223182091896225 * 36171030181095027097726275 := rfl
  have hBridge23 : ((q11EdgeS004G038082E2LogY ^ 2) * q11EdgeS004G038082E2LogH4) = N3.frac (1344969790987236888462812473735652590357546356) (1468398905007505441976149146074875228977861756875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1468398905007505441976149146074875228977861756875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10278792335052538093833044022524126602845032298125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1468398905007505441976149146074875228977861756875 + (1344969790987236888462812473735652590357546356 : Int) * 7) * (10278792335052538093833044022524126602845032298125 : Int) = (1477813693544416100195388833391024797110364581367 : Int) * 7 * 1468398905007505441976149146074875228977861756875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G038082E2LogY ^ 2) * q11EdgeS004G038082E2LogH4)) = N3.frac (1477813693544416100195388833391024797110364581367) (10278792335052538093833044022524126602845032298125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10278792335052538093833044022524126602845032298125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10278792335052538093833044022524126602845032298125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1477813693544416100195388833391024797110364581367 : Int) * 10278792335052538093833044022524126602845032298125 = (1477813693544416100195388833391024797110364581367 : Int) * 10278792335052538093833044022524126602845032298125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G038082E2LogY ^ 2) * q11EdgeS004G038082E2LogH4)) = q11EdgeS004G038082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082E2LogY ^ 2) 3 2 q11EdgeS004G038082E2LogH4 q11EdgeS004G038082E2LogH3 q11EdgeS004G038082E2LogH4_exact hBridge32
theorem q11EdgeS004G038082E2LogH2_exact : hsum (q11EdgeS004G038082E2LogY ^ 2) 2 4 = q11EdgeS004G038082E2LogH2 := by
  have hBridge1 : q11EdgeS004G038082E2LogY = N3.frac (54697609647) (604453423535) := rfl
  have hInt2 : (604453423535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (604453423535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (365363941223182091896225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54697609647 : Int) * (54697609647 : Int) * (365363941223182091896225 : Int) = (2991828501095587464609 : Int) * 604453423535 * 604453423535 := rfl
  have hBridge6 : (q11EdgeS004G038082E2LogY * q11EdgeS004G038082E2LogY) = N3.frac (2991828501095587464609) (365363941223182091896225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082E2LogY ^ 2) = (q11EdgeS004G038082E2LogY * q11EdgeS004G038082E2LogY) := pow_two q11EdgeS004G038082E2LogY
  have hBridge8 : (q11EdgeS004G038082E2LogY ^ 2) = N3.frac (2991828501095587464609) (365363941223182091896225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082E2LogH2 = N3.frac (755521380837541551365973701869699722230870962572007379024327895365756128) (3755500078549430135519377467217181586185908364973603132517861950762078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082E2LogH3 = N3.frac (1477813693544416100195388833391024797110364581367) (10278792335052538093833044022524126602845032298125) := rfl
  have hInt19 : (365363941223182091896225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10278792335052538093833044022524126602845032298125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3755500078549430135519377467217181586185908364973603132517861950762078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2991828501095587464609 : Int) * (1477813693544416100195388833391024797110364581367 : Int) * (3755500078549430135519377467217181586185908364973603132517861950762078125 : Int) = (4421365127655524262098208426263404993689289577286752520755505213340503 : Int) * 365363941223182091896225 * 10278792335052538093833044022524126602845032298125 := rfl
  have hBridge23 : ((q11EdgeS004G038082E2LogY ^ 2) * q11EdgeS004G038082E2LogH3) = N3.frac (4421365127655524262098208426263404993689289577286752520755505213340503) (3755500078549430135519377467217181586185908364973603132517861950762078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3755500078549430135519377467217181586185908364973603132517861950762078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3755500078549430135519377467217181586185908364973603132517861950762078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3755500078549430135519377467217181586185908364973603132517861950762078125 + (4421365127655524262098208426263404993689289577286752520755505213340503 : Int) * 5) * (3755500078549430135519377467217181586185908364973603132517861950762078125 : Int) = (755521380837541551365973701869699722230870962572007379024327895365756128 : Int) * 5 * 3755500078549430135519377467217181586185908364973603132517861950762078125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G038082E2LogY ^ 2) * q11EdgeS004G038082E2LogH3)) = N3.frac (755521380837541551365973701869699722230870962572007379024327895365756128) (3755500078549430135519377467217181586185908364973603132517861950762078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3755500078549430135519377467217181586185908364973603132517861950762078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3755500078549430135519377467217181586185908364973603132517861950762078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (755521380837541551365973701869699722230870962572007379024327895365756128 : Int) * 3755500078549430135519377467217181586185908364973603132517861950762078125 = (755521380837541551365973701869699722230870962572007379024327895365756128 : Int) * 3755500078549430135519377467217181586185908364973603132517861950762078125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G038082E2LogY ^ 2) * q11EdgeS004G038082E2LogH3)) = q11EdgeS004G038082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082E2LogY ^ 2) 2 3 q11EdgeS004G038082E2LogH3 q11EdgeS004G038082E2LogH2 q11EdgeS004G038082E2LogH3_exact hBridge32
theorem q11EdgeS004G038082E2LogH1_exact : hsum (q11EdgeS004G038082E2LogY ^ 2) 1 5 = q11EdgeS004G038082E2LogH1 := by
  have hBridge1 : q11EdgeS004G038082E2LogY = N3.frac (54697609647) (604453423535) := rfl
  have hInt2 : (604453423535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (604453423535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (365363941223182091896225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54697609647 : Int) * (54697609647 : Int) * (365363941223182091896225 : Int) = (2991828501095587464609 : Int) * 604453423535 * 604453423535 := rfl
  have hBridge6 : (q11EdgeS004G038082E2LogY * q11EdgeS004G038082E2LogY) = N3.frac (2991828501095587464609) (365363941223182091896225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082E2LogY ^ 2) = (q11EdgeS004G038082E2LogY * q11EdgeS004G038082E2LogY) := pow_two q11EdgeS004G038082E2LogY
  have hBridge8 : (q11EdgeS004G038082E2LogY ^ 2) = N3.frac (2991828501095587464609) (365363941223182091896225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082E2LogH1 = N3.frac (1378905481163920272576824836440728844351532440041621621525365100408378378945573360655590017199981) (4116372929888369163793868867071976473797549740940024936526010779627004428683393273793808527734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082E2LogH2 = N3.frac (755521380837541551365973701869699722230870962572007379024327895365756128) (3755500078549430135519377467217181586185908364973603132517861950762078125) := rfl
  have hInt19 : (365363941223182091896225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3755500078549430135519377467217181586185908364973603132517861950762078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1372124309962789721264622955690658824599183246980008312175336926542334809561131091264602842578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2991828501095587464609 : Int) * (755521380837541551365973701869699722230870962572007379024327895365756128 : Int) * (1372124309962789721264622955690658824599183246980008312175336926542334809561131091264602842578125 : Int) = (2260390400376850437400626916690006584116397687204436450009391288681189794814089796995724873952 : Int) * 365363941223182091896225 * 3755500078549430135519377467217181586185908364973603132517861950762078125 := rfl
  have hBridge23 : ((q11EdgeS004G038082E2LogY ^ 2) * q11EdgeS004G038082E2LogH2) = N3.frac (2260390400376850437400626916690006584116397687204436450009391288681189794814089796995724873952) (1372124309962789721264622955690658824599183246980008312175336926542334809561131091264602842578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1372124309962789721264622955690658824599183246980008312175336926542334809561131091264602842578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4116372929888369163793868867071976473797549740940024936526010779627004428683393273793808527734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1372124309962789721264622955690658824599183246980008312175336926542334809561131091264602842578125 + (2260390400376850437400626916690006584116397687204436450009391288681189794814089796995724873952 : Int) * 3) * (4116372929888369163793868867071976473797549740940024936526010779627004428683393273793808527734375 : Int) = (1378905481163920272576824836440728844351532440041621621525365100408378378945573360655590017199981 : Int) * 3 * 1372124309962789721264622955690658824599183246980008312175336926542334809561131091264602842578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G038082E2LogY ^ 2) * q11EdgeS004G038082E2LogH2)) = N3.frac (1378905481163920272576824836440728844351532440041621621525365100408378378945573360655590017199981) (4116372929888369163793868867071976473797549740940024936526010779627004428683393273793808527734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4116372929888369163793868867071976473797549740940024936526010779627004428683393273793808527734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4116372929888369163793868867071976473797549740940024936526010779627004428683393273793808527734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1378905481163920272576824836440728844351532440041621621525365100408378378945573360655590017199981 : Int) * 4116372929888369163793868867071976473797549740940024936526010779627004428683393273793808527734375 = (1378905481163920272576824836440728844351532440041621621525365100408378378945573360655590017199981 : Int) * 4116372929888369163793868867071976473797549740940024936526010779627004428683393273793808527734375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G038082E2LogY ^ 2) * q11EdgeS004G038082E2LogH2)) = q11EdgeS004G038082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082E2LogY ^ 2) 1 4 q11EdgeS004G038082E2LogH2 q11EdgeS004G038082E2LogH1 q11EdgeS004G038082E2LogH2_exact hBridge32
theorem q11EdgeS004G038082E2LogH0_exact : hsum (q11EdgeS004G038082E2LogY ^ 2) 0 6 = q11EdgeS004G038082E2LogH0 := by
  have hBridge1 : q11EdgeS004G038082E2LogY = N3.frac (54697609647) (604453423535) := rfl
  have hInt2 : (604453423535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (604453423535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (365363941223182091896225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54697609647 : Int) * (54697609647 : Int) * (365363941223182091896225 : Int) = (2991828501095587464609 : Int) * 604453423535 * 604453423535 := rfl
  have hBridge6 : (q11EdgeS004G038082E2LogY * q11EdgeS004G038082E2LogY) = N3.frac (2991828501095587464609) (365363941223182091896225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082E2LogY ^ 2) = (q11EdgeS004G038082E2LogY * q11EdgeS004G038082E2LogY) := pow_two q11EdgeS004G038082E2LogY
  have hBridge8 : (q11EdgeS004G038082E2LogY ^ 2) = N3.frac (2991828501095587464609) (365363941223182091896225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082E2LogH0 = N3.frac (502699895309098370222449447386064642170357156602993582435445017092021032238129900501723441350876580275795316910659402268) (501324745736143989754693798851754418560013630603300844178710078317665352837312355732410012336616959350373450948955078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082E2LogH1 = N3.frac (1378905481163920272576824836440728844351532440041621621525365100408378378945573360655590017199981) (4116372929888369163793868867071976473797549740940024936526010779627004428683393273793808527734375) := rfl
  have hInt19 : (365363941223182091896225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4116372929888369163793868867071976473797549740940024936526010779627004428683393273793808527734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (501324745736143989754693798851754418560013630603300844178710078317665352837312355732410012336616959350373450948955078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2991828501095587464609 : Int) * (1378905481163920272576824836440728844351532440041621621525365100408378378945573360655590017199981 : Int) * (501324745736143989754693798851754418560013630603300844178710078317665352837312355732410012336616959350373450948955078125 : Int) = (1375149572954380467755648534310223610343525999692738256734938774355679400817544769313429014259620925421865961704324143 : Int) * 365363941223182091896225 * 4116372929888369163793868867071976473797549740940024936526010779627004428683393273793808527734375 := rfl
  have hBridge23 : ((q11EdgeS004G038082E2LogY ^ 2) * q11EdgeS004G038082E2LogH1) = N3.frac (1375149572954380467755648534310223610343525999692738256734938774355679400817544769313429014259620925421865961704324143) (501324745736143989754693798851754418560013630603300844178710078317665352837312355732410012336616959350373450948955078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (501324745736143989754693798851754418560013630603300844178710078317665352837312355732410012336616959350373450948955078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (501324745736143989754693798851754418560013630603300844178710078317665352837312355732410012336616959350373450948955078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 501324745736143989754693798851754418560013630603300844178710078317665352837312355732410012336616959350373450948955078125 + (1375149572954380467755648534310223610343525999692738256734938774355679400817544769313429014259620925421865961704324143 : Int) * 1) * (501324745736143989754693798851754418560013630603300844178710078317665352837312355732410012336616959350373450948955078125 : Int) = (502699895309098370222449447386064642170357156602993582435445017092021032238129900501723441350876580275795316910659402268 : Int) * 1 * 501324745736143989754693798851754418560013630603300844178710078317665352837312355732410012336616959350373450948955078125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G038082E2LogY ^ 2) * q11EdgeS004G038082E2LogH1)) = N3.frac (502699895309098370222449447386064642170357156602993582435445017092021032238129900501723441350876580275795316910659402268) (501324745736143989754693798851754418560013630603300844178710078317665352837312355732410012336616959350373450948955078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (501324745736143989754693798851754418560013630603300844178710078317665352837312355732410012336616959350373450948955078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (501324745736143989754693798851754418560013630603300844178710078317665352837312355732410012336616959350373450948955078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (502699895309098370222449447386064642170357156602993582435445017092021032238129900501723441350876580275795316910659402268 : Int) * 501324745736143989754693798851754418560013630603300844178710078317665352837312355732410012336616959350373450948955078125 = (502699895309098370222449447386064642170357156602993582435445017092021032238129900501723441350876580275795316910659402268 : Int) * 501324745736143989754693798851754418560013630603300844178710078317665352837312355732410012336616959350373450948955078125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G038082E2LogY ^ 2) * q11EdgeS004G038082E2LogH1)) = q11EdgeS004G038082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082E2LogY ^ 2) 0 5 q11EdgeS004G038082E2LogH1 q11EdgeS004G038082E2LogH0 q11EdgeS004G038082E2LogH1_exact hBridge32
theorem q11EdgeS004G038082E2LogP0_exact : (q11EdgeS004G038082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G038082E2LogP0 := by
  have hBridge1 : q11EdgeS004G038082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G038082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G038082E2LogP1_exact : (q11EdgeS004G038082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G038082E2LogP1 := by
  have hBridge1 : q11EdgeS004G038082E2LogP1 = N3.frac (2991828501095587464609) (365363941223182091896225) := rfl
  have hBridge2 : q11EdgeS004G038082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G038082E2LogY = N3.frac (54697609647) (604453423535) := rfl
  have hInt4 : (604453423535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (604453423535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (365363941223182091896225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (54697609647 : Int) * (54697609647 : Int) * (365363941223182091896225 : Int) = (2991828501095587464609 : Int) * 604453423535 * 604453423535 := rfl
  have hBridge8 : (q11EdgeS004G038082E2LogY * q11EdgeS004G038082E2LogY) = N3.frac (2991828501095587464609) (365363941223182091896225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082E2LogY ^ 2) = (q11EdgeS004G038082E2LogY * q11EdgeS004G038082E2LogY) := pow_two q11EdgeS004G038082E2LogY
  have hBridge10 : (q11EdgeS004G038082E2LogY ^ 2) = N3.frac (2991828501095587464609) (365363941223182091896225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (365363941223182091896225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (365363941223182091896225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2991828501095587464609 : Int) * (365363941223182091896225 : Int) = (2991828501095587464609 : Int) * 1 * 365363941223182091896225 := rfl
  have hBridge15 : (q11EdgeS004G038082E2LogP0 * (q11EdgeS004G038082E2LogY ^ 2)) = N3.frac (2991828501095587464609) (365363941223182091896225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (365363941223182091896225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (365363941223182091896225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2991828501095587464609 : Int) * 365363941223182091896225 = (2991828501095587464609 : Int) * 365363941223182091896225 := rfl
  have hBridge19 : (q11EdgeS004G038082E2LogP0 * (q11EdgeS004G038082E2LogY ^ 2)) = q11EdgeS004G038082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082E2LogY ^ 2) 0 q11EdgeS004G038082E2LogP0 q11EdgeS004G038082E2LogP1 q11EdgeS004G038082E2LogP0_exact hBridge19
theorem q11EdgeS004G038082E2LogP2_exact : (q11EdgeS004G038082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G038082E2LogP2 := by
  have hBridge1 : q11EdgeS004G038082E2LogP2 = N3.frac (8951037779967869602920207005608376827522881) (133490809546136858361468104188625020816169250625) := rfl
  have hBridge2 : q11EdgeS004G038082E2LogP1 = N3.frac (2991828501095587464609) (365363941223182091896225) := rfl
  have hBridge3 : q11EdgeS004G038082E2LogY = N3.frac (54697609647) (604453423535) := rfl
  have hInt4 : (604453423535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (604453423535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (365363941223182091896225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (54697609647 : Int) * (54697609647 : Int) * (365363941223182091896225 : Int) = (2991828501095587464609 : Int) * 604453423535 * 604453423535 := rfl
  have hBridge8 : (q11EdgeS004G038082E2LogY * q11EdgeS004G038082E2LogY) = N3.frac (2991828501095587464609) (365363941223182091896225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082E2LogY ^ 2) = (q11EdgeS004G038082E2LogY * q11EdgeS004G038082E2LogY) := pow_two q11EdgeS004G038082E2LogY
  have hBridge10 : (q11EdgeS004G038082E2LogY ^ 2) = N3.frac (2991828501095587464609) (365363941223182091896225) := hBridge9.trans hBridge8
  have hInt11 : (365363941223182091896225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (365363941223182091896225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (133490809546136858361468104188625020816169250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2991828501095587464609 : Int) * (2991828501095587464609 : Int) * (133490809546136858361468104188625020816169250625 : Int) = (8951037779967869602920207005608376827522881 : Int) * 365363941223182091896225 * 365363941223182091896225 := rfl
  have hBridge15 : (q11EdgeS004G038082E2LogP1 * (q11EdgeS004G038082E2LogY ^ 2)) = N3.frac (8951037779967869602920207005608376827522881) (133490809546136858361468104188625020816169250625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (133490809546136858361468104188625020816169250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (133490809546136858361468104188625020816169250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8951037779967869602920207005608376827522881 : Int) * 133490809546136858361468104188625020816169250625 = (8951037779967869602920207005608376827522881 : Int) * 133490809546136858361468104188625020816169250625 := rfl
  have hBridge19 : (q11EdgeS004G038082E2LogP1 * (q11EdgeS004G038082E2LogY ^ 2)) = q11EdgeS004G038082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082E2LogY ^ 2) 1 q11EdgeS004G038082E2LogP1 q11EdgeS004G038082E2LogP2 q11EdgeS004G038082E2LogP1_exact hBridge19
theorem q11EdgeS004G038082E2LogP3_exact : (q11EdgeS004G038082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G038082E2LogP3 := by
  have hBridge1 : q11EdgeS004G038082E2LogP3 = N3.frac (26779969944491246149274728813025270807130461189946160084725218529) (48772728292849742019732174898924436184232576168488352370361843516390625) := rfl
  have hBridge2 : q11EdgeS004G038082E2LogP2 = N3.frac (8951037779967869602920207005608376827522881) (133490809546136858361468104188625020816169250625) := rfl
  have hBridge3 : q11EdgeS004G038082E2LogY = N3.frac (54697609647) (604453423535) := rfl
  have hInt4 : (604453423535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (604453423535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (365363941223182091896225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (54697609647 : Int) * (54697609647 : Int) * (365363941223182091896225 : Int) = (2991828501095587464609 : Int) * 604453423535 * 604453423535 := rfl
  have hBridge8 : (q11EdgeS004G038082E2LogY * q11EdgeS004G038082E2LogY) = N3.frac (2991828501095587464609) (365363941223182091896225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082E2LogY ^ 2) = (q11EdgeS004G038082E2LogY * q11EdgeS004G038082E2LogY) := pow_two q11EdgeS004G038082E2LogY
  have hBridge10 : (q11EdgeS004G038082E2LogY ^ 2) = N3.frac (2991828501095587464609) (365363941223182091896225) := hBridge9.trans hBridge8
  have hInt11 : (133490809546136858361468104188625020816169250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (365363941223182091896225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (48772728292849742019732174898924436184232576168488352370361843516390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8951037779967869602920207005608376827522881 : Int) * (2991828501095587464609 : Int) * (48772728292849742019732174898924436184232576168488352370361843516390625 : Int) = (26779969944491246149274728813025270807130461189946160084725218529 : Int) * 133490809546136858361468104188625020816169250625 * 365363941223182091896225 := rfl
  have hBridge15 : (q11EdgeS004G038082E2LogP2 * (q11EdgeS004G038082E2LogY ^ 2)) = N3.frac (26779969944491246149274728813025270807130461189946160084725218529) (48772728292849742019732174898924436184232576168488352370361843516390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (48772728292849742019732174898924436184232576168488352370361843516390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (48772728292849742019732174898924436184232576168488352370361843516390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26779969944491246149274728813025270807130461189946160084725218529 : Int) * 48772728292849742019732174898924436184232576168488352370361843516390625 = (26779969944491246149274728813025270807130461189946160084725218529 : Int) * 48772728292849742019732174898924436184232576168488352370361843516390625 := rfl
  have hBridge19 : (q11EdgeS004G038082E2LogP2 * (q11EdgeS004G038082E2LogY ^ 2)) = q11EdgeS004G038082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082E2LogY ^ 2) 2 q11EdgeS004G038082E2LogP2 q11EdgeS004G038082E2LogP3 q11EdgeS004G038082E2LogP2_exact hBridge19
theorem q11EdgeS004G038082E2LogP4_exact : (q11EdgeS004G038082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G038082E2LogP4 := by
  have hBridge1 : q11EdgeS004G038082E2LogP4 = N3.frac (80121077338412127603705774827659010905449313464854520220829310152229615296630578540161) (17819796233282983393047051372605958761028353856883224833445934110939413111183520665774062890625) := rfl
  have hBridge2 : q11EdgeS004G038082E2LogP3 = N3.frac (26779969944491246149274728813025270807130461189946160084725218529) (48772728292849742019732174898924436184232576168488352370361843516390625) := rfl
  have hBridge3 : q11EdgeS004G038082E2LogY = N3.frac (54697609647) (604453423535) := rfl
  have hInt4 : (604453423535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (604453423535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (365363941223182091896225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (54697609647 : Int) * (54697609647 : Int) * (365363941223182091896225 : Int) = (2991828501095587464609 : Int) * 604453423535 * 604453423535 := rfl
  have hBridge8 : (q11EdgeS004G038082E2LogY * q11EdgeS004G038082E2LogY) = N3.frac (2991828501095587464609) (365363941223182091896225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082E2LogY ^ 2) = (q11EdgeS004G038082E2LogY * q11EdgeS004G038082E2LogY) := pow_two q11EdgeS004G038082E2LogY
  have hBridge10 : (q11EdgeS004G038082E2LogY ^ 2) = N3.frac (2991828501095587464609) (365363941223182091896225) := hBridge9.trans hBridge8
  have hInt11 : (48772728292849742019732174898924436184232576168488352370361843516390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (365363941223182091896225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17819796233282983393047051372605958761028353856883224833445934110939413111183520665774062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26779969944491246149274728813025270807130461189946160084725218529 : Int) * (2991828501095587464609 : Int) * (17819796233282983393047051372605958761028353856883224833445934110939413111183520665774062890625 : Int) = (80121077338412127603705774827659010905449313464854520220829310152229615296630578540161 : Int) * 48772728292849742019732174898924436184232576168488352370361843516390625 * 365363941223182091896225 := rfl
  have hBridge15 : (q11EdgeS004G038082E2LogP3 * (q11EdgeS004G038082E2LogY ^ 2)) = N3.frac (80121077338412127603705774827659010905449313464854520220829310152229615296630578540161) (17819796233282983393047051372605958761028353856883224833445934110939413111183520665774062890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17819796233282983393047051372605958761028353856883224833445934110939413111183520665774062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17819796233282983393047051372605958761028353856883224833445934110939413111183520665774062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (80121077338412127603705774827659010905449313464854520220829310152229615296630578540161 : Int) * 17819796233282983393047051372605958761028353856883224833445934110939413111183520665774062890625 = (80121077338412127603705774827659010905449313464854520220829310152229615296630578540161 : Int) * 17819796233282983393047051372605958761028353856883224833445934110939413111183520665774062890625 := rfl
  have hBridge19 : (q11EdgeS004G038082E2LogP3 * (q11EdgeS004G038082E2LogY ^ 2)) = q11EdgeS004G038082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082E2LogY ^ 2) 3 q11EdgeS004G038082E2LogP3 q11EdgeS004G038082E2LogP4 q11EdgeS004G038082E2LogP3_exact hBridge19
theorem q11EdgeS004G038082E2LogP5_exact : (q11EdgeS004G038082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G038082E2LogP5 := by
  have hBridge1 : q11EdgeS004G038082E2LogP5 = N3.frac (239708522719545196093336191511254209664980851014279396711423072586551408289531066899181013391815834472662049) (6510710983586285581229789595477330111169008189653257716606624393735913673211848775745584575800220251303551311025390625) := rfl
  have hBridge2 : q11EdgeS004G038082E2LogP4 = N3.frac (80121077338412127603705774827659010905449313464854520220829310152229615296630578540161) (17819796233282983393047051372605958761028353856883224833445934110939413111183520665774062890625) := rfl
  have hBridge3 : q11EdgeS004G038082E2LogY = N3.frac (54697609647) (604453423535) := rfl
  have hInt4 : (604453423535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (604453423535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (365363941223182091896225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (54697609647 : Int) * (54697609647 : Int) * (365363941223182091896225 : Int) = (2991828501095587464609 : Int) * 604453423535 * 604453423535 := rfl
  have hBridge8 : (q11EdgeS004G038082E2LogY * q11EdgeS004G038082E2LogY) = N3.frac (2991828501095587464609) (365363941223182091896225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082E2LogY ^ 2) = (q11EdgeS004G038082E2LogY * q11EdgeS004G038082E2LogY) := pow_two q11EdgeS004G038082E2LogY
  have hBridge10 : (q11EdgeS004G038082E2LogY ^ 2) = N3.frac (2991828501095587464609) (365363941223182091896225) := hBridge9.trans hBridge8
  have hInt11 : (17819796233282983393047051372605958761028353856883224833445934110939413111183520665774062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (365363941223182091896225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6510710983586285581229789595477330111169008189653257716606624393735913673211848775745584575800220251303551311025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (80121077338412127603705774827659010905449313464854520220829310152229615296630578540161 : Int) * (2991828501095587464609 : Int) * (6510710983586285581229789595477330111169008189653257716606624393735913673211848775745584575800220251303551311025390625 : Int) = (239708522719545196093336191511254209664980851014279396711423072586551408289531066899181013391815834472662049 : Int) * 17819796233282983393047051372605958761028353856883224833445934110939413111183520665774062890625 * 365363941223182091896225 := rfl
  have hBridge15 : (q11EdgeS004G038082E2LogP4 * (q11EdgeS004G038082E2LogY ^ 2)) = N3.frac (239708522719545196093336191511254209664980851014279396711423072586551408289531066899181013391815834472662049) (6510710983586285581229789595477330111169008189653257716606624393735913673211848775745584575800220251303551311025390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6510710983586285581229789595477330111169008189653257716606624393735913673211848775745584575800220251303551311025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6510710983586285581229789595477330111169008189653257716606624393735913673211848775745584575800220251303551311025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (239708522719545196093336191511254209664980851014279396711423072586551408289531066899181013391815834472662049 : Int) * 6510710983586285581229789595477330111169008189653257716606624393735913673211848775745584575800220251303551311025390625 = (239708522719545196093336191511254209664980851014279396711423072586551408289531066899181013391815834472662049 : Int) * 6510710983586285581229789595477330111169008189653257716606624393735913673211848775745584575800220251303551311025390625 := rfl
  have hBridge19 : (q11EdgeS004G038082E2LogP4 * (q11EdgeS004G038082E2LogY ^ 2)) = q11EdgeS004G038082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082E2LogY ^ 2) 4 q11EdgeS004G038082E2LogP4 q11EdgeS004G038082E2LogP5 q11EdgeS004G038082E2LogP4_exact hBridge19
theorem q11EdgeS004G038082E2LogP6_exact : (q11EdgeS004G038082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G038082E2LogP6 := by
  have hBridge1 : q11EdgeS004G038082E2LogP6 = N3.frac (717166790227854477361607272802312344998740229675309479901311354420227316559199726703142109506128770207083574667159934786804923841) (2378779025128145710558107399411026694021019806747621543873440422128231886591827659261312321484160518371303584684977921859416432503027587890625) := rfl
  have hBridge2 : q11EdgeS004G038082E2LogP5 = N3.frac (239708522719545196093336191511254209664980851014279396711423072586551408289531066899181013391815834472662049) (6510710983586285581229789595477330111169008189653257716606624393735913673211848775745584575800220251303551311025390625) := rfl
  have hBridge3 : q11EdgeS004G038082E2LogY = N3.frac (54697609647) (604453423535) := rfl
  have hInt4 : (604453423535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (604453423535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (365363941223182091896225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (54697609647 : Int) * (54697609647 : Int) * (365363941223182091896225 : Int) = (2991828501095587464609 : Int) * 604453423535 * 604453423535 := rfl
  have hBridge8 : (q11EdgeS004G038082E2LogY * q11EdgeS004G038082E2LogY) = N3.frac (2991828501095587464609) (365363941223182091896225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082E2LogY ^ 2) = (q11EdgeS004G038082E2LogY * q11EdgeS004G038082E2LogY) := pow_two q11EdgeS004G038082E2LogY
  have hBridge10 : (q11EdgeS004G038082E2LogY ^ 2) = N3.frac (2991828501095587464609) (365363941223182091896225) := hBridge9.trans hBridge8
  have hInt11 : (6510710983586285581229789595477330111169008189653257716606624393735913673211848775745584575800220251303551311025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (365363941223182091896225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2378779025128145710558107399411026694021019806747621543873440422128231886591827659261312321484160518371303584684977921859416432503027587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (239708522719545196093336191511254209664980851014279396711423072586551408289531066899181013391815834472662049 : Int) * (2991828501095587464609 : Int) * (2378779025128145710558107399411026694021019806747621543873440422128231886591827659261312321484160518371303584684977921859416432503027587890625 : Int) = (717166790227854477361607272802312344998740229675309479901311354420227316559199726703142109506128770207083574667159934786804923841 : Int) * 6510710983586285581229789595477330111169008189653257716606624393735913673211848775745584575800220251303551311025390625 * 365363941223182091896225 := rfl
  have hBridge15 : (q11EdgeS004G038082E2LogP5 * (q11EdgeS004G038082E2LogY ^ 2)) = N3.frac (717166790227854477361607272802312344998740229675309479901311354420227316559199726703142109506128770207083574667159934786804923841) (2378779025128145710558107399411026694021019806747621543873440422128231886591827659261312321484160518371303584684977921859416432503027587890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2378779025128145710558107399411026694021019806747621543873440422128231886591827659261312321484160518371303584684977921859416432503027587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2378779025128145710558107399411026694021019806747621543873440422128231886591827659261312321484160518371303584684977921859416432503027587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (717166790227854477361607272802312344998740229675309479901311354420227316559199726703142109506128770207083574667159934786804923841 : Int) * 2378779025128145710558107399411026694021019806747621543873440422128231886591827659261312321484160518371303584684977921859416432503027587890625 = (717166790227854477361607272802312344998740229675309479901311354420227316559199726703142109506128770207083574667159934786804923841 : Int) * 2378779025128145710558107399411026694021019806747621543873440422128231886591827659261312321484160518371303584684977921859416432503027587890625 := rfl
  have hBridge19 : (q11EdgeS004G038082E2LogP5 * (q11EdgeS004G038082E2LogY ^ 2)) = q11EdgeS004G038082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082E2LogY ^ 2) 5 q11EdgeS004G038082E2LogP5 q11EdgeS004G038082E2LogP6 q11EdgeS004G038082E2LogP5_exact hBridge19
def q11EdgeS004G038082E2LogPositive : QI := ⟨((199537708579 : Rat) / 1099511627776), ((199537708581 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G038082E2LogPositive_exact : logPos q11EdgeS004G038082E2LogArgument q11EdgeS004G038082E2LogK = q11EdgeS004G038082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G038082E2LogArgument q11EdgeS004G038082E2LogK q11EdgeS004G038082E2LogDown q11EdgeS004G038082E2LogUp q11EdgeS004G038082E2LogY q11EdgeS004G038082E2LogH0 q11EdgeS004G038082E2LogP6 q11EdgeS004G038082E2LogPositive
    q11EdgeS004G038082E2LogDown_exact q11EdgeS004G038082E2LogUp_exact q11EdgeS004G038082E2LogY_exact q11EdgeS004G038082E2LogH0_exact q11EdgeS004G038082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082E2LogDown = N3.frac (329575516591) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G038082E2LogUp = N3.frac (1318302066365) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G038082E2LogY = N3.frac (54697609647) (604453423535) := rfl
  have hBridge7 : q11EdgeS004G038082E2LogH0 = N3.frac (502699895309098370222449447386064642170357156602993582435445017092021032238129900501723441350876580275795316910659402268) (501324745736143989754693798851754418560013630603300844178710078317665352837312355732410012336616959350373450948955078125) := rfl
  have hBridge8 : q11EdgeS004G038082E2LogP6 = N3.frac (717166790227854477361607272802312344998740229675309479901311354420227316559199726703142109506128770207083574667159934786804923841) (2378779025128145710558107399411026694021019806747621543873440422128231886591827659261312321484160518371303584684977921859416432503027587890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (329575516591 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 329575516590 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G038082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (604453423535 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 604453423534 rfl
  have hInt15 : (0 : Int) * 604453423535 ≤ (54697609647 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54697609647 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G038082E2LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (604453423535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (501324745736143989754693798851754418560013630603300844178710078317665352837312355732410012336616959350373450948955078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (303027458863025628396938631551577610239663583874430042735376882199320795790967179310611014313179705919275162006868291503579638671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (54697609647 : Int) * (502699895309098370222449447386064642170357156602993582435445017092021032238129900501723441350876580275795316910659402268 : Int) * (303027458863025628396938631551577610239663583874430042735376882199320795790967179310611014313179705919275162006868291503579638671875 : Int) = (27496482643204829061951428429313828304942930626443391523700087121630609499675232046922218245759745549199711846849905958625410479396 : Int) * 604453423535 * 501324745736143989754693798851754418560013630603300844178710078317665352837312355732410012336616959350373450948955078125 := rfl
  have hBridge21 : (q11EdgeS004G038082E2LogY * q11EdgeS004G038082E2LogH0) = N3.frac (27496482643204829061951428429313828304942930626443391523700087121630609499675232046922218245759745549199711846849905958625410479396) (303027458863025628396938631551577610239663583874430042735376882199320795790967179310611014313179705919275162006868291503579638671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (303027458863025628396938631551577610239663583874430042735376882199320795790967179310611014313179705919275162006868291503579638671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (303027458863025628396938631551577610239663583874430042735376882199320795790967179310611014313179705919275162006868291503579638671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (27496482643204829061951428429313828304942930626443391523700087121630609499675232046922218245759745549199711846849905958625410479396 : Int) * (303027458863025628396938631551577610239663583874430042735376882199320795790967179310611014313179705919275162006868291503579638671875 : Int) = (54992965286409658123902856858627656609885861252886783047400174243261218999350464093844436491519491098399423693699811917250820958792 : Int) * 1 * 303027458863025628396938631551577610239663583874430042735376882199320795790967179310611014313179705919275162006868291503579638671875 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G038082E2LogY * q11EdgeS004G038082E2LogH0)) = N3.frac (54992965286409658123902856858627656609885861252886783047400174243261218999350464093844436491519491098399423693699811917250820958792) (303027458863025628396938631551577610239663583874430042735376882199320795790967179310611014313179705919275162006868291503579638671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (604453423535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2378779025128145710558107399411026694021019806747621543873440422128231886591827659261312321484160518371303584684977921859416432503027587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1437861125571957466833173213124210727830278337440643935912823267914265334626782091793205681897979357605014714063652699353813975603691274753041390380859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (54697609647 : Int) * (717166790227854477361607272802312344998740229675309479901311354420227316559199726703142109506128770207083574667159934786804923841 : Int) * (1437861125571957466833173213124210727830278337440643935912823267914265334626782091793205681897979357605014714063652699353813975603691274753041390380859375 : Int) = (39227309143675118389046393072257120445710285789535203485560520547486461762161405817917549354134359426903220721449692063086631890592581894127 : Int) * 604453423535 * 2378779025128145710558107399411026694021019806747621543873440422128231886591827659261312321484160518371303584684977921859416432503027587890625 := rfl
  have hBridge31 : (q11EdgeS004G038082E2LogY * q11EdgeS004G038082E2LogP6) = N3.frac (39227309143675118389046393072257120445710285789535203485560520547486461762161405817917549354134359426903220721449692063086631890592581894127) (1437861125571957466833173213124210727830278337440643935912823267914265334626782091793205681897979357605014714063652699353813975603691274753041390380859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (604453423535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (604453423535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (365363941223182091896225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (54697609647 : Int) * (54697609647 : Int) * (365363941223182091896225 : Int) = (2991828501095587464609 : Int) * 604453423535 * 604453423535 := rfl
  have hBridge36 : (q11EdgeS004G038082E2LogY * q11EdgeS004G038082E2LogY) = N3.frac (2991828501095587464609) (365363941223182091896225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G038082E2LogY ^ 2) = (q11EdgeS004G038082E2LogY * q11EdgeS004G038082E2LogY) := pow_two q11EdgeS004G038082E2LogY
  have hBridge38 : (q11EdgeS004G038082E2LogY ^ 2) = N3.frac (2991828501095587464609) (365363941223182091896225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (365363941223182091896225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (365363941223182091896225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 365363941223182091896225 - (2991828501095587464609 : Int) * 1) * (365363941223182091896225 : Int) = (362372112722086504431616 : Int) * 1 * 365363941223182091896225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G038082E2LogY ^ 2)) = N3.frac (362372112722086504431616) (365363941223182091896225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1437861125571957466833173213124210727830278337440643935912823267914265334626782091793205681897979357605014714063652699353813975603691274753041390380859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (365363941223182091896225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1426087019233763041422380737739054882340981243070978683369732206330493104562250653039068404550434895638093772602154560981958781178615688698265600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (362372112722086504431616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (39227309143675118389046393072257120445710285789535203485560520547486461762161405817917549354134359426903220721449692063086631890592581894127 : Int) * 365363941223182091896225 * (1426087019233763041422380737739054882340981243070978683369732206330493104562250653039068404550434895638093772602154560981958781178615688698265600000000000 : Int) = (39227309143675118389046393072257120445710285789535203485560520547486461762161405817917549354134359426903220721449692063086631890592581894127 : Int) * 1437861125571957466833173213124210727830278337440643935912823267914265334626782091793205681897979357605014714063652699353813975603691274753041390380859375 * (362372112722086504431616 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G038082E2LogY * q11EdgeS004G038082E2LogP6) / ((1 : Rat) - (q11EdgeS004G038082E2LogY ^ 2))) = N3.frac (39227309143675118389046393072257120445710285789535203485560520547486461762161405817917549354134359426903220721449692063086631890592581894127) (1426087019233763041422380737739054882340981243070978683369732206330493104562250653039068404550434895638093772602154560981958781178615688698265600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1426087019233763041422380737739054882340981243070978683369732206330493104562250653039068404550434895638093772602154560981958781178615688698265600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (713043509616881520711190368869527441170490621535489341684866103165246552281125326519534202275217447819046886301077280490979390589307844349132800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (39227309143675118389046393072257120445710285789535203485560520547486461762161405817917549354134359426903220721449692063086631890592581894127 : Int) * (713043509616881520711190368869527441170490621535489341684866103165246552281125326519534202275217447819046886301077280490979390589307844349132800000000000 : Int) = (39227309143675118389046393072257120445710285789535203485560520547486461762161405817917549354134359426903220721449692063086631890592581894127 : Int) * 1 * 1426087019233763041422380737739054882340981243070978683369732206330493104562250653039068404550434895638093772602154560981958781178615688698265600000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G038082E2LogY * q11EdgeS004G038082E2LogP6) / ((1 : Rat) - (q11EdgeS004G038082E2LogY ^ 2)))) = N3.frac (39227309143675118389046393072257120445710285789535203485560520547486461762161405817917549354134359426903220721449692063086631890592581894127) (713043509616881520711190368869527441170490621535489341684866103165246552281125326519534202275217447819046886301077280490979390589307844349132800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS004G038082E2LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS004G038082E2LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS004G038082E2LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G038082E2LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1318302066365 : Int) * 274877906944 - (329575516591 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS004G038082E2LogUp - q11EdgeS004G038082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1318302066364 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (329575516591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1318302066364 : Int) = (1 : Int) * 1099511627776 * (329575516591 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G038082E2LogUp - q11EdgeS004G038082E2LogDown) / q11EdgeS004G038082E2LogDown) = N3.frac (1) (1318302066364) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (303027458863025628396938631551577610239663583874430042735376882199320795790967179310611014313179705919275162006868291503579638671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (713043509616881520711190368869527441170490621535489341684866103165246552281125326519534202275217447819046886301077280490979390589307844349132800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (54904350240499877094761658402953612970127777858232679309734689943723984525646650142004133575191743482066610245182950597805413075376704014883225600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((54992965286409658123902856858627656609885861252886783047400174243261218999350464093844436491519491098399423693699811917250820958792 : Int) * 713043509616881520711190368869527441170490621535489341684866103165246552281125326519534202275217447819046886301077280490979390589307844349132800000000000 - (39227309143675118389046393072257120445710285789535203485560520547486461762161405817917549354134359426903220721449692063086631890592581894127 : Int) * 303027458863025628396938631551577610239663583874430042735376882199320795790967179310611014313179705919275162006868291503579638671875) * (54904350240499877094761658402953612970127777858232679309734689943723984525646650142004133575191743482066610245182950597805413075376704014883225600000000000 : Int) = (9963958507841294888970631203022939974133647144818659156109590898695716618209427089476995491155567876115878783971567681495537820879363642566511212253136157 : Int) * 303027458863025628396938631551577610239663583874430042735376882199320795790967179310611014313179705919275162006868291503579638671875 * 713043509616881520711190368869527441170490621535489341684866103165246552281125326519534202275217447819046886301077280490979390589307844349132800000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G038082E2LogY * q11EdgeS004G038082E2LogH0)) - ((2 : Rat) * ((q11EdgeS004G038082E2LogY * q11EdgeS004G038082E2LogP6) / ((1 : Rat) - (q11EdgeS004G038082E2LogY ^ 2))))) = N3.frac (9963958507841294888970631203022939974133647144818659156109590898695716618209427089476995491155567876115878783971567681495537820879363642566511212253136157) (54904350240499877094761658402953612970127777858232679309734689943723984525646650142004133575191743482066610245182950597805413075376704014883225600000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G038082E2LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (54904350240499877094761658402953612970127777858232679309734689943723984525646650142004133575191743482066610245182950597805413075376704014883225600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (54904350240499877094761658402953612970127777858232679309734689943723984525646650142004133575191743482066610245182950597805413075376704014883225600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((9963958507841294888970631203022939974133647144818659156109590898695716618209427089476995491155567876115878783971567681495537820879363642566511212253136157 : Int) * 1 + (0 : Int) * 54904350240499877094761658402953612970127777858232679309734689943723984525646650142004133575191743482066610245182950597805413075376704014883225600000000000) * (54904350240499877094761658402953612970127777858232679309734689943723984525646650142004133575191743482066610245182950597805413075376704014883225600000000000 : Int) = (9963958507841294888970631203022939974133647144818659156109590898695716618209427089476995491155567876115878783971567681495537820879363642566511212253136157 : Int) * 54904350240499877094761658402953612970127777858232679309734689943723984525646650142004133575191743482066610245182950597805413075376704014883225600000000000 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G038082E2LogY * q11EdgeS004G038082E2LogH0)) - ((2 : Rat) * ((q11EdgeS004G038082E2LogY * q11EdgeS004G038082E2LogP6) / ((1 : Rat) - (q11EdgeS004G038082E2LogY ^ 2))))) + ((q11EdgeS004G038082E2LogK : Rat) * L2.lo)) = N3.frac (9963958507841294888970631203022939974133647144818659156109590898695716618209427089476995491155567876115878783971567681495537820879363642566511212253136157) (54904350240499877094761658402953612970127777858232679309734689943723984525646650142004133575191743482066610245182950597805413075376704014883225600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (303027458863025628396938631551577610239663583874430042735376882199320795790967179310611014313179705919275162006868291503579638671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (713043509616881520711190368869527441170490621535489341684866103165246552281125326519534202275217447819046886301077280490979390589307844349132800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (10980870048099975418952331680590722594025555571646535861946937988744796905129330028400826715038348696413322049036590119561082615075340802976645120000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((54992965286409658123902856858627656609885861252886783047400174243261218999350464093844436491519491098399423693699811917250820958792 : Int) * 713043509616881520711190368869527441170490621535489341684866103165246552281125326519534202275217447819046886301077280490979390589307844349132800000000000 + (39227309143675118389046393072257120445710285789535203485560520547486461762161405817917549354134359426903220721449692063086631890592581894127 : Int) * 303027458863025628396938631551577610239663583874430042735376882199320795790967179310611014313179705919275162006868291503579638671875) * (10980870048099975418952331680590722594025555571646535861946937988744796905129330028400826715038348696413322049036590119561082615075340802976645120000000000 : Int) = (1992791701569467178915751434250970623733354948273459708024235864006498587674748000917673669530305435743283095064662155497328214691415796775532493972966343 : Int) * 303027458863025628396938631551577610239663583874430042735376882199320795790967179310611014313179705919275162006868291503579638671875 * 713043509616881520711190368869527441170490621535489341684866103165246552281125326519534202275217447819046886301077280490979390589307844349132800000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G038082E2LogY * q11EdgeS004G038082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G038082E2LogY * q11EdgeS004G038082E2LogP6) / ((1 : Rat) - (q11EdgeS004G038082E2LogY ^ 2))))) = N3.frac (1992791701569467178915751434250970623733354948273459708024235864006498587674748000917673669530305435743283095064662155497328214691415796775532493972966343) (10980870048099975418952331680590722594025555571646535861946937988744796905129330028400826715038348696413322049036590119561082615075340802976645120000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (10980870048099975418952331680590722594025555571646535861946937988744796905129330028400826715038348696413322049036590119561082615075340802976645120000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1318302066364 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (10980870048099975418952331680590722594025555571646535861946937988744796905129330028400826715038348696413322049036590119561082615075340802976645120000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1992791701569467178915751434250970623733354948273459708024235864006498587674748000917673669530305435743283095064662155497328214691415796775532493972966343 : Int) * 1318302066364 + (1 : Int) * 10980870048099975418952331680590722594025555571646535861946937988744796905129330028400826715038348696413322049036590119561082615075340802976645120000000000) * (10980870048099975418952331680590722594025555571646535861946937988744796905129330028400826715038348696413322049036590119561082615075340802976645120000000000 : Int) = (1992791701577796734279634188923448705839166273541844922838845976033303874658943376094217019849335465389699061392304935893133661343494319751706573972966343 : Int) * 10980870048099975418952331680590722594025555571646535861946937988744796905129330028400826715038348696413322049036590119561082615075340802976645120000000000 * 1318302066364 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G038082E2LogY * q11EdgeS004G038082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G038082E2LogY * q11EdgeS004G038082E2LogP6) / ((1 : Rat) - (q11EdgeS004G038082E2LogY ^ 2))))) + ((q11EdgeS004G038082E2LogUp - q11EdgeS004G038082E2LogDown) / q11EdgeS004G038082E2LogDown)) = N3.frac (1992791701577796734279634188923448705839166273541844922838845976033303874658943376094217019849335465389699061392304935893133661343494319751706573972966343) (10980870048099975418952331680590722594025555571646535861946937988744796905129330028400826715038348696413322049036590119561082615075340802976645120000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G038082E2LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (10980870048099975418952331680590722594025555571646535861946937988744796905129330028400826715038348696413322049036590119561082615075340802976645120000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (10980870048099975418952331680590722594025555571646535861946937988744796905129330028400826715038348696413322049036590119561082615075340802976645120000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1992791701577796734279634188923448705839166273541844922838845976033303874658943376094217019849335465389699061392304935893133661343494319751706573972966343 : Int) * 1 + (0 : Int) * 10980870048099975418952331680590722594025555571646535861946937988744796905129330028400826715038348696413322049036590119561082615075340802976645120000000000) * (10980870048099975418952331680590722594025555571646535861946937988744796905129330028400826715038348696413322049036590119561082615075340802976645120000000000 : Int) = (1992791701577796734279634188923448705839166273541844922838845976033303874658943376094217019849335465389699061392304935893133661343494319751706573972966343 : Int) * 10980870048099975418952331680590722594025555571646535861946937988744796905129330028400826715038348696413322049036590119561082615075340802976645120000000000 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G038082E2LogY * q11EdgeS004G038082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G038082E2LogY * q11EdgeS004G038082E2LogP6) / ((1 : Rat) - (q11EdgeS004G038082E2LogY ^ 2))))) + ((q11EdgeS004G038082E2LogUp - q11EdgeS004G038082E2LogDown) / q11EdgeS004G038082E2LogDown)) + ((q11EdgeS004G038082E2LogK : Rat) * L2.hi)) = N3.frac (1992791701577796734279634188923448705839166273541844922838845976033303874658943376094217019849335465389699061392304935893133661343494319751706573972966343) (10980870048099975418952331680590722594025555571646535861946937988744796905129330028400826715038348696413322049036590119561082615075340802976645120000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (54904350240499877094761658402953612970127777858232679309734689943723984525646650142004133575191743482066610245182950597805413075376704014883225600000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (199537708579 : Int) * 54904350240499877094761658402953612970127777858232679309734689943723984525646650142004133575191743482066610245182950597805413075376704014883225600000000000 ≤ (9963958507841294888970631203022939974133647144818659156109590898695716618209427089476995491155567876115878783971567681495537820879363642566511212253136157 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40893164223858941222625285140314536902297592991579344672643759915074274056451540646271551742295006395590504659462752332408111998029036841488350144031096832 rfl
  have hInt114 : (9963958507841294888970631203022939974133647144818659156109590898695716618209427089476995491155567876115878783971567681495537820879363642566511212253136157 : Int) * 1099511627776 < ((199537708579 : Int)+1) * 54904350240499877094761658402953612970127777858232679309734689943723984525646650142004133575191743482066610245182950597805413075376704014883225600000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14011186016640935872136373262639076067830184866653334637090930028649710469195109495732581832896737086476105585720198265397301077347667173394875455968903167 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G038082E2LogY * q11EdgeS004G038082E2LogH0)) - ((2 : Rat) * ((q11EdgeS004G038082E2LogY * q11EdgeS004G038082E2LogP6) / ((1 : Rat) - (q11EdgeS004G038082E2LogY ^ 2))))) + ((q11EdgeS004G038082E2LogK : Rat) * L2.lo))) = N3.frac (199537708579) 1099511627776 := root129_rdn_cert (199537708579 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (10980870048099975418952331680590722594025555571646535861946937988744796905129330028400826715038348696413322049036590119561082615075340802976645120000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((199537708581 : Int)-1) * 10980870048099975418952331680590722594025555571646535861946937988744796905129330028400826715038348696413322049036590119561082615075340802976645120000000000 < (1992791701577796734279634188923448705839166273541844922838845976033303874658943376094217019849335465389699061392304935893133661343494319751706573972966343 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7684636955383758035829348394569348748912208373013434212234821966520545867878236138345814113170178923880967950532060009116498689471712802297249611191943167 rfl
  have hInt118 : (1992791701577796734279634188923448705839166273541844922838845976033303874658943376094217019849335465389699061392304935893133661343494319751706573972966343 : Int) * 1099511627776 ≤ (199537708581 : Int) * 10980870048099975418952331680590722594025555571646535861946937988744796905129330028400826715038348696413322049036590119561082615075340802976645120000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3296233092716217383122983286021373845113347198633101649712116022224251037251093890055012601868169772532354098504530110444583925603628000679395508808056832 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G038082E2LogY * q11EdgeS004G038082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G038082E2LogY * q11EdgeS004G038082E2LogP6) / ((1 : Rat) - (q11EdgeS004G038082E2LogY ^ 2))))) + ((q11EdgeS004G038082E2LogUp - q11EdgeS004G038082E2LogDown) / q11EdgeS004G038082E2LogDown)) + ((q11EdgeS004G038082E2LogK : Rat) * L2.hi))) = N3.frac (199537708581) 1099511627776 := root129_rup_cert (199537708581 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G038082E2LogPositive.lo = N3.frac (199537708579) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G038082E2LogPositive.hi = N3.frac (199537708581) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (199537708579 : Int) * 1099511627776 = (199537708579 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G038082E2LogY * q11EdgeS004G038082E2LogH0)) - ((2 : Rat) * ((q11EdgeS004G038082E2LogY * q11EdgeS004G038082E2LogP6) / ((1 : Rat) - (q11EdgeS004G038082E2LogY ^ 2))))) + ((q11EdgeS004G038082E2LogK : Rat) * L2.lo))) = q11EdgeS004G038082E2LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (199537708581 : Int) * 1099511627776 = (199537708581 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G038082E2LogY * q11EdgeS004G038082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G038082E2LogY * q11EdgeS004G038082E2LogP6) / ((1 : Rat) - (q11EdgeS004G038082E2LogY ^ 2))))) + ((q11EdgeS004G038082E2LogUp - q11EdgeS004G038082E2LogDown) / q11EdgeS004G038082E2LogDown)) + ((q11EdgeS004G038082E2LogK : Rat) * L2.hi))) = q11EdgeS004G038082E2LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G038082E2LogValue : QI := ⟨((199537708579 : Rat) / 1099511627776), ((199537708581 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G038082E2LogValue_exact : logI q11EdgeS004G038082E2LogArgument = q11EdgeS004G038082E2LogValue := by
  refine q11LogI082_exact q11EdgeS004G038082E2LogArgument q11EdgeS004G038082E2LogK q11EdgeS004G038082E2LogPositive q11EdgeS004G038082E2LogValue q11EdgeS004G038082E2LogK_exact q11EdgeS004G038082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082E2LogArgument = N3.frac (95619204346060921184917435645991018077361) (79749876526471513328433663506334025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (79749876526471513328433663506334025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79749876526471513328433663506334024999999 rfl
  have hInt7 : (0 : Int) * 79749876526471513328433663506334025000000 < (95619204346060921184917435645991018077361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 95619204346060921184917435645991018077360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G038082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G038082E2LogPositive.lo = N3.frac (199537708579) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G038082E2LogPositive.hi = N3.frac (199537708581) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G038082E2LogValue.lo = N3.frac (199537708579) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G038082E2LogValue.hi = N3.frac (199537708581) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (199537708579 : Int) * 1099511627776 = (199537708579 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G038082E2LogPositive.lo = q11EdgeS004G038082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (199537708581 : Int) * 1099511627776 = (199537708581 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G038082E2LogPositive.hi = q11EdgeS004G038082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G038082E2AtanMagnitude : Rat := ((95896923617435416519 : Rat) / 293977863770000000000)
def q11EdgeS004G038082E2AtanReduced : Rat := ((95896923617435416519 : Rat) / 293977863770000000000)
def q11EdgeS004G038082E2AtanRatio : Rat := ((89609830699741666076 : Rat) / 1271808378697435416519)
def q11EdgeS004G038082E2AtanDown : Rat := ((77470043811 : Rat) / 1099511627776)
def q11EdgeS004G038082E2AtanUp : Rat := ((19367510953 : Rat) / 274877906944)
def q11EdgeS004G038082E2AtanIndex : Nat := 1
theorem q11EdgeS004G038082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G038082E2AtanArgument = q11EdgeS004G038082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS004G038082E2AtanArgument = N3.frac (-95896923617435416519) (293977863770000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (293977863770000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293977863769999999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (-95896923617435416519 : Int) * 1 < (0 : Int) * 293977863770000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 95896923617435416518 rfl
  have hBridge6 : q11EdgeS004G038082E2AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS004G038082E2AtanArgument) = N3.frac (95896923617435416519) (293977863770000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-95896923617435416519) (293977863770000000000))
  have hBridge8 : q11EdgeS004G038082E2AtanMagnitude = N3.frac (95896923617435416519) (293977863770000000000) := rfl
  have hInt9 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (95896923617435416519 : Int) * 293977863770000000000 = (95896923617435416519 : Int) * 293977863770000000000 := rfl
  have hBridge12 : (-q11EdgeS004G038082E2AtanArgument) = q11EdgeS004G038082E2AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS004G038082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS004G038082E2AtanMagnitude = q11EdgeS004G038082E2AtanReduced := by
  have hBridge1 : q11EdgeS004G038082E2AtanMagnitude = N3.frac (95896923617435416519) (293977863770000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (293977863770000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293977863769999999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (95896923617435416519 : Int) * 1 ≤ (1 : Int) * 293977863770000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 198080940152564583481 rfl
  have hBridge6 : q11EdgeS004G038082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G038082E2AtanReduced = N3.frac (95896923617435416519) (293977863770000000000) := rfl
  have hInt8 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (95896923617435416519 : Int) * 293977863770000000000 = (95896923617435416519 : Int) * 293977863770000000000 := rfl
  have hBridge11 : q11EdgeS004G038082E2AtanMagnitude = q11EdgeS004G038082E2AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G038082E2AtanIndex_exact : atIdx q11EdgeS004G038082E2AtanReduced = q11EdgeS004G038082E2AtanIndex := by
  have hBridge1 : q11EdgeS004G038082E2AtanReduced = N3.frac (95896923617435416519) (293977863770000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (293977863770000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293977863769999999999 rfl
  have hInt12 : (1 : Int) * 293977863770000000000 ≤ (95896923617435416519 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 473197525169483332152 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G038082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (293977863770000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293977863769999999999 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (95896923617435416519 : Int) * 8 < (3 : Int) * 293977863770000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 114758202370516667847 rfl
  have hBridge25 : q11EdgeS004G038082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G038082E2AtanIndex]
theorem q11EdgeS004G038082E2AtanRatio_exact : (q11EdgeS004G038082E2AtanReduced - (q11EdgeS004G038082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS004G038082E2AtanReduced * ((q11EdgeS004G038082E2AtanIndex : Rat) / 4)) = q11EdgeS004G038082E2AtanRatio := by
  have hBridge1 : q11EdgeS004G038082E2AtanReduced = N3.frac (95896923617435416519) (293977863770000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G038082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G038082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G038082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G038082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((95896923617435416519 : Int) * 4 - (1 : Int) * 293977863770000000000) * (293977863770000000000 : Int) = (22402457674935416519 : Int) * 293977863770000000000 * 4 := rfl
  have hBridge16 : (q11EdgeS004G038082E2AtanReduced - ((q11EdgeS004G038082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (22402457674935416519) (293977863770000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1175911455080000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (95896923617435416519 : Int) * (1 : Int) * (1175911455080000000000 : Int) = (95896923617435416519 : Int) * 293977863770000000000 * 4 := rfl
  have hBridge22 : (q11EdgeS004G038082E2AtanReduced * ((q11EdgeS004G038082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (95896923617435416519) (1175911455080000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1175911455080000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1175911455080000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1175911455080000000000 + (95896923617435416519 : Int) * 1) * (1175911455080000000000 : Int) = (1271808378697435416519 : Int) * 1 * 1175911455080000000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G038082E2AtanReduced * ((q11EdgeS004G038082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1271808378697435416519) (1175911455080000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1175911455080000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1271808378697435416519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1271808378697435416519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (22402457674935416519 : Int) * 1175911455080000000000 * (1271808378697435416519 : Int) = (89609830699741666076 : Int) * 293977863770000000000 * (1271808378697435416519 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G038082E2AtanReduced - ((q11EdgeS004G038082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G038082E2AtanReduced * ((q11EdgeS004G038082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (89609830699741666076) (1271808378697435416519) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G038082E2AtanRatio = N3.frac (89609830699741666076) (1271808378697435416519) := rfl
  have hInt35 : (1271808378697435416519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1271808378697435416519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (89609830699741666076 : Int) * 1271808378697435416519 = (89609830699741666076 : Int) * 1271808378697435416519 := rfl
  have hBridge38 : ((q11EdgeS004G038082E2AtanReduced - ((q11EdgeS004G038082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G038082E2AtanReduced * ((q11EdgeS004G038082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G038082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G038082E2AtanDown_exact : rdn q11EdgeS004G038082E2AtanRatio = q11EdgeS004G038082E2AtanDown := by
  have hBridge1 : q11EdgeS004G038082E2AtanRatio = N3.frac (89609830699741666076) (1271808378697435416519) := rfl
  have hInt2 : 0 < (1271808378697435416519 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (77470043811 : Int) * 1271808378697435416519 ≤ (89609830699741666076 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 517535538843035413067 rfl
  have hInt4 : (89609830699741666076 : Int) * 1099511627776 < ((77470043811 : Int)+1) * 1271808378697435416519 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 754272839854400003451 rfl
  have hBridge5 : (rdn q11EdgeS004G038082E2AtanRatio) = N3.frac (77470043811) 1099511627776 := root129_rdn_cert (77470043811 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G038082E2AtanDown = N3.frac (77470043811) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (77470043811 : Int) * 1099511627776 = (77470043811 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G038082E2AtanRatio) = q11EdgeS004G038082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G038082E2AtanUp_exact : rup q11EdgeS004G038082E2AtanRatio = q11EdgeS004G038082E2AtanUp := by
  have hBridge1 : q11EdgeS004G038082E2AtanRatio = N3.frac (89609830699741666076) (1271808378697435416519) := rfl
  have hInt2 : 0 < (1271808378697435416519 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((77470043812 : Int)-1) * 1271808378697435416519 < (89609830699741666076 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 517535538843035413066 rfl
  have hInt4 : (89609830699741666076 : Int) * 1099511627776 ≤ (77470043812 : Int) * 1271808378697435416519 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 754272839854400003452 rfl
  have hBridge5 : (rup q11EdgeS004G038082E2AtanRatio) = N3.frac (77470043812) 1099511627776 := root129_rup_cert (77470043812 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G038082E2AtanUp = N3.frac (19367510953) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (77470043812 : Int) * 274877906944 = (19367510953 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G038082E2AtanRatio) = q11EdgeS004G038082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G038082E2AtanH0 : Rat := ((992525935364314785143038236968044108372907637249444191156556651676982870427188569419836274709382161325470277412608142956197 : Rat) / (385 * 2 ^ 400))
def q11EdgeS004G038082E2AtanH1 : Rat := ((819914155203758068530266652718415474177925838243407672231059963780070521894573952949248534358643209 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS004G038082E2AtanH2 : Rat := ((135566654395004006089048255270779173876237273490364263361229946736835133077 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G038082E2AtanH3 : Rat := ((16014695325261013173075974679652722503300152023735 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G038082E2AtanH4 : Rat := ((13244169546568216587134447 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G038082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G038082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G038082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G038082E2AtanP1 : Rat := ((6001607688078259403721 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G038082E2AtanP2 : Rat := ((36019294841600069822066623348366766468645841 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G038082E2AtanP3 : Rat := ((216173676840504569802206351345585188393104569897874688358986574361 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G038082E2AtanP4 : Rat := ((1297389600886117398973768312451589503485489275736471918304105767549914276669336286597281 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G038082E2AtanP5 : Rat := ((7786423403110906730710704935210736257391481047922998568785105541951446789514221013896420289170259575119882601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G038082E2AtanP6 : Rat := ((46731058558742901804331011620237361909282223639901817128109212333982668337770639398812553574960754913681971848014709307445782558321 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G038082E2AtanH6_exact : hsum (-q11EdgeS004G038082E2AtanDown ^ 2) 6 0 = q11EdgeS004G038082E2AtanH6 := by
  have hBridge1 : q11EdgeS004G038082E2AtanDown = N3.frac (77470043811) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77470043811 : Int) * (77470043811 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6001607688078259403721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G038082E2AtanDown * q11EdgeS004G038082E2AtanDown) = N3.frac (6001607688078259403721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082E2AtanDown ^ 2) = (q11EdgeS004G038082E2AtanDown * q11EdgeS004G038082E2AtanDown) := pow_two q11EdgeS004G038082E2AtanDown
  have hBridge8 : (q11EdgeS004G038082E2AtanDown ^ 2) = N3.frac (6001607688078259403721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082E2AtanDown ^ 2)) = N3.frac (-6001607688078259403721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6001607688078259403721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G038082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G038082E2AtanH5_exact : hsum (-q11EdgeS004G038082E2AtanDown ^ 2) 5 1 = q11EdgeS004G038082E2AtanH5 := by
  have hBridge1 : q11EdgeS004G038082E2AtanDown = N3.frac (77470043811) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77470043811 : Int) * (77470043811 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6001607688078259403721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G038082E2AtanDown * q11EdgeS004G038082E2AtanDown) = N3.frac (6001607688078259403721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082E2AtanDown ^ 2) = (q11EdgeS004G038082E2AtanDown * q11EdgeS004G038082E2AtanDown) := pow_two q11EdgeS004G038082E2AtanDown
  have hBridge8 : (q11EdgeS004G038082E2AtanDown ^ 2) = N3.frac (6001607688078259403721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082E2AtanDown ^ 2)) = N3.frac (-6001607688078259403721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6001607688078259403721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-6001607688078259403721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G038082E2AtanDown ^ 2)) * q11EdgeS004G038082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G038082E2AtanDown ^ 2)) * q11EdgeS004G038082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G038082E2AtanDown ^ 2)) * q11EdgeS004G038082E2AtanH6)) = q11EdgeS004G038082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082E2AtanDown ^ 2) 5 0 q11EdgeS004G038082E2AtanH6 q11EdgeS004G038082E2AtanH5 q11EdgeS004G038082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_36b61aea2231174a : q11EdgeS004G038082E2AtanH4 = N3.frac (13244169546568216587134447) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G038082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082E2AtanH4_exact : hsum (-q11EdgeS004G038082E2AtanDown ^ 2) 4 2 = q11EdgeS004G038082E2AtanH4 := by
  have hBridge1 : q11EdgeS004G038082E2AtanDown = N3.frac (77470043811) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77470043811 : Int) * (77470043811 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6001607688078259403721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G038082E2AtanDown * q11EdgeS004G038082E2AtanDown) = N3.frac (6001607688078259403721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082E2AtanDown ^ 2) = (q11EdgeS004G038082E2AtanDown * q11EdgeS004G038082E2AtanDown) := pow_two q11EdgeS004G038082E2AtanDown
  have hBridge8 : (q11EdgeS004G038082E2AtanDown ^ 2) = N3.frac (6001607688078259403721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082E2AtanDown ^ 2)) = N3.frac (-6001607688078259403721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6001607688078259403721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082E2AtanH4 = N3.frac (13244169546568216587134447) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_36b61aea2231174a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6001607688078259403721 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-6001607688078259403721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G038082E2AtanDown ^ 2)) * q11EdgeS004G038082E2AtanH5) = N3.frac (-6001607688078259403721) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-6001607688078259403721 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13244169546568216587134447 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G038082E2AtanDown ^ 2)) * q11EdgeS004G038082E2AtanH5)) = N3.frac (13244169546568216587134447) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13244169546568216587134447 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13244169546568216587134447 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G038082E2AtanDown ^ 2)) * q11EdgeS004G038082E2AtanH5)) = q11EdgeS004G038082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082E2AtanDown ^ 2) 4 1 q11EdgeS004G038082E2AtanH5 q11EdgeS004G038082E2AtanH4 q11EdgeS004G038082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_af65d50093421af6 : q11EdgeS004G038082E2AtanH3 = N3.frac (16014695325261013173075974679652722503300152023735) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G038082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082E2AtanH3_exact : hsum (-q11EdgeS004G038082E2AtanDown ^ 2) 3 3 = q11EdgeS004G038082E2AtanH3 := by
  have hBridge1 : q11EdgeS004G038082E2AtanDown = N3.frac (77470043811) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77470043811 : Int) * (77470043811 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6001607688078259403721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G038082E2AtanDown * q11EdgeS004G038082E2AtanDown) = N3.frac (6001607688078259403721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082E2AtanDown ^ 2) = (q11EdgeS004G038082E2AtanDown * q11EdgeS004G038082E2AtanDown) := pow_two q11EdgeS004G038082E2AtanDown
  have hBridge8 : (q11EdgeS004G038082E2AtanDown ^ 2) = N3.frac (6001607688078259403721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082E2AtanDown ^ 2)) = N3.frac (-6001607688078259403721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6001607688078259403721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082E2AtanH3 = N3.frac (16014695325261013173075974679652722503300152023735) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_af65d50093421af6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082E2AtanH4 = N3.frac (13244169546568216587134447) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_36b61aea2231174a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6001607688078259403721 : Int) * (13244169546568216587134447 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-8831812196988418166365497175198673273586564143 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G038082E2AtanDown ^ 2)) * q11EdgeS004G038082E2AtanH4) = N3.frac (-8831812196988418166365497175198673273586564143) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-8831812196988418166365497175198673273586564143 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16014695325261013173075974679652722503300152023735 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G038082E2AtanDown ^ 2)) * q11EdgeS004G038082E2AtanH4)) = N3.frac (16014695325261013173075974679652722503300152023735) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16014695325261013173075974679652722503300152023735 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16014695325261013173075974679652722503300152023735 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G038082E2AtanDown ^ 2)) * q11EdgeS004G038082E2AtanH4)) = q11EdgeS004G038082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082E2AtanDown ^ 2) 3 2 q11EdgeS004G038082E2AtanH4 q11EdgeS004G038082E2AtanH3 q11EdgeS004G038082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_81a77e3c7b11a5e9 : q11EdgeS004G038082E2AtanH2 = N3.frac (135566654395004006089048255270779173876237273490364263361229946736835133077) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G038082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082E2AtanH2_exact : hsum (-q11EdgeS004G038082E2AtanDown ^ 2) 2 4 = q11EdgeS004G038082E2AtanH2 := by
  have hBridge1 : q11EdgeS004G038082E2AtanDown = N3.frac (77470043811) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77470043811 : Int) * (77470043811 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6001607688078259403721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G038082E2AtanDown * q11EdgeS004G038082E2AtanDown) = N3.frac (6001607688078259403721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082E2AtanDown ^ 2) = (q11EdgeS004G038082E2AtanDown * q11EdgeS004G038082E2AtanDown) := pow_two q11EdgeS004G038082E2AtanDown
  have hBridge8 : (q11EdgeS004G038082E2AtanDown ^ 2) = N3.frac (6001607688078259403721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082E2AtanDown ^ 2)) = N3.frac (-6001607688078259403721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6001607688078259403721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082E2AtanH2 = N3.frac (135566654395004006089048255270779173876237273490364263361229946736835133077) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_81a77e3c7b11a5e9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082E2AtanH3 = N3.frac (16014695325261013173075974679652722503300152023735) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_af65d50093421af6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-6001607688078259403721 : Int) * (16014695325261013173075974679652722503300152023735 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-96113918586317457773130457285110368495797313811679282826746152539317935 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G038082E2AtanDown ^ 2)) * q11EdgeS004G038082E2AtanH3) = N3.frac (-96113918586317457773130457285110368495797313811679282826746152539317935) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-96113918586317457773130457285110368495797313811679282826746152539317935 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135566654395004006089048255270779173876237273490364263361229946736835133077 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G038082E2AtanDown ^ 2)) * q11EdgeS004G038082E2AtanH3)) = N3.frac (135566654395004006089048255270779173876237273490364263361229946736835133077) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135566654395004006089048255270779173876237273490364263361229946736835133077 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135566654395004006089048255270779173876237273490364263361229946736835133077 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G038082E2AtanDown ^ 2)) * q11EdgeS004G038082E2AtanH3)) = q11EdgeS004G038082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082E2AtanDown ^ 2) 2 3 q11EdgeS004G038082E2AtanH3 q11EdgeS004G038082E2AtanH2 q11EdgeS004G038082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e6058c70bff1088a : q11EdgeS004G038082E2AtanH1 = N3.frac (819914155203758068530266652718415474177925838243407672231059963780070521894573952949248534358643209) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G038082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082E2AtanH1_exact : hsum (-q11EdgeS004G038082E2AtanDown ^ 2) 1 5 = q11EdgeS004G038082E2AtanH1 := by
  have hBridge1 : q11EdgeS004G038082E2AtanDown = N3.frac (77470043811) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77470043811 : Int) * (77470043811 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6001607688078259403721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G038082E2AtanDown * q11EdgeS004G038082E2AtanDown) = N3.frac (6001607688078259403721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082E2AtanDown ^ 2) = (q11EdgeS004G038082E2AtanDown * q11EdgeS004G038082E2AtanDown) := pow_two q11EdgeS004G038082E2AtanDown
  have hBridge8 : (q11EdgeS004G038082E2AtanDown ^ 2) = N3.frac (6001607688078259403721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082E2AtanDown ^ 2)) = N3.frac (-6001607688078259403721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6001607688078259403721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082E2AtanH1 = N3.frac (819914155203758068530266652718415474177925838243407672231059963780070521894573952949248534358643209) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e6058c70bff1088a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082E2AtanH2 = N3.frac (135566654395004006089048255270779173876237273490364263361229946736835133077) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_81a77e3c7b11a5e9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-6001607688078259403721 : Int) * (135566654395004006089048255270779173876237273490364263361229946736835133077 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-813617875264104397272234718954029981371800954634548066183685077161357510324219603197289703979517 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G038082E2AtanDown ^ 2)) * q11EdgeS004G038082E2AtanH2) = N3.frac (-813617875264104397272234718954029981371800954634548066183685077161357510324219603197289703979517) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-813617875264104397272234718954029981371800954634548066183685077161357510324219603197289703979517 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (819914155203758068530266652718415474177925838243407672231059963780070521894573952949248534358643209 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G038082E2AtanDown ^ 2)) * q11EdgeS004G038082E2AtanH2)) = N3.frac (819914155203758068530266652718415474177925838243407672231059963780070521894573952949248534358643209) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (819914155203758068530266652718415474177925838243407672231059963780070521894573952949248534358643209 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (819914155203758068530266652718415474177925838243407672231059963780070521894573952949248534358643209 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G038082E2AtanDown ^ 2)) * q11EdgeS004G038082E2AtanH2)) = q11EdgeS004G038082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082E2AtanDown ^ 2) 1 4 q11EdgeS004G038082E2AtanH2 q11EdgeS004G038082E2AtanH1 q11EdgeS004G038082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_188d19d0605f8a55 : q11EdgeS004G038082E2AtanH0 = N3.frac (992525935364314785143038236968044108372907637249444191156556651676982870427188569419836274709382161325470277412608142956197) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G038082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082E2AtanH0_exact : hsum (-q11EdgeS004G038082E2AtanDown ^ 2) 0 6 = q11EdgeS004G038082E2AtanH0 := by
  have hBridge1 : q11EdgeS004G038082E2AtanDown = N3.frac (77470043811) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77470043811 : Int) * (77470043811 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6001607688078259403721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G038082E2AtanDown * q11EdgeS004G038082E2AtanDown) = N3.frac (6001607688078259403721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082E2AtanDown ^ 2) = (q11EdgeS004G038082E2AtanDown * q11EdgeS004G038082E2AtanDown) := pow_two q11EdgeS004G038082E2AtanDown
  have hBridge8 : (q11EdgeS004G038082E2AtanDown ^ 2) = N3.frac (6001607688078259403721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082E2AtanDown ^ 2)) = N3.frac (-6001607688078259403721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6001607688078259403721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082E2AtanH0 = N3.frac (992525935364314785143038236968044108372907637249444191156556651676982870427188569419836274709382161325470277412608142956197) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_188d19d0605f8a55
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082E2AtanH1 = N3.frac (819914155203758068530266652718415474177925838243407672231059963780070521894573952949248534358643209) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e6058c70bff1088a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-6001607688078259403721 : Int) * (819914155203758068530266652718415474177925838243407672231059963780070521894573952949248534358643209 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-1640267699145021874490644253115463244029092989806861283247200591166464049295290512577186303470903777352443796899641993563 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G038082E2AtanDown ^ 2)) * q11EdgeS004G038082E2AtanH1) = N3.frac (-1640267699145021874490644253115463244029092989806861283247200591166464049295290512577186303470903777352443796899641993563) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-1640267699145021874490644253115463244029092989806861283247200591166464049295290512577186303470903777352443796899641993563 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (992525935364314785143038236968044108372907637249444191156556651676982870427188569419836274709382161325470277412608142956197 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G038082E2AtanDown ^ 2)) * q11EdgeS004G038082E2AtanH1)) = N3.frac (992525935364314785143038236968044108372907637249444191156556651676982870427188569419836274709382161325470277412608142956197) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (992525935364314785143038236968044108372907637249444191156556651676982870427188569419836274709382161325470277412608142956197 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (992525935364314785143038236968044108372907637249444191156556651676982870427188569419836274709382161325470277412608142956197 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G038082E2AtanDown ^ 2)) * q11EdgeS004G038082E2AtanH1)) = q11EdgeS004G038082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082E2AtanDown ^ 2) 0 5 q11EdgeS004G038082E2AtanH1 q11EdgeS004G038082E2AtanH0 q11EdgeS004G038082E2AtanH1_exact hBridge33
theorem q11EdgeS004G038082E2AtanP0_exact : (q11EdgeS004G038082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G038082E2AtanP0 := by
  have hBridge1 : q11EdgeS004G038082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G038082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8e0e1caa13abb9f5 : q11EdgeS004G038082E2AtanP1 = N3.frac (6001607688078259403721) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G038082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082E2AtanP1_exact : (q11EdgeS004G038082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G038082E2AtanP1 := by
  have hBridge1 : q11EdgeS004G038082E2AtanP1 = N3.frac (6001607688078259403721) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8e0e1caa13abb9f5
  have hBridge2 : q11EdgeS004G038082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G038082E2AtanDown = N3.frac (77470043811) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (77470043811 : Int) * (77470043811 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6001607688078259403721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G038082E2AtanDown * q11EdgeS004G038082E2AtanDown) = N3.frac (6001607688078259403721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082E2AtanDown ^ 2) = (q11EdgeS004G038082E2AtanDown * q11EdgeS004G038082E2AtanDown) := pow_two q11EdgeS004G038082E2AtanDown
  have hBridge10 : (q11EdgeS004G038082E2AtanDown ^ 2) = N3.frac (6001607688078259403721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6001607688078259403721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6001607688078259403721 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082E2AtanP0 * (q11EdgeS004G038082E2AtanDown ^ 2)) = N3.frac (6001607688078259403721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6001607688078259403721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (6001607688078259403721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082E2AtanP0 * (q11EdgeS004G038082E2AtanDown ^ 2)) = q11EdgeS004G038082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082E2AtanDown ^ 2) 0 q11EdgeS004G038082E2AtanP0 q11EdgeS004G038082E2AtanP1 q11EdgeS004G038082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_829271944c3c48d9 : q11EdgeS004G038082E2AtanP2 = N3.frac (36019294841600069822066623348366766468645841) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G038082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082E2AtanP2_exact : (q11EdgeS004G038082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G038082E2AtanP2 := by
  have hBridge1 : q11EdgeS004G038082E2AtanP2 = N3.frac (36019294841600069822066623348366766468645841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_829271944c3c48d9
  have hBridge2 : q11EdgeS004G038082E2AtanP1 = N3.frac (6001607688078259403721) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8e0e1caa13abb9f5
  have hBridge3 : q11EdgeS004G038082E2AtanDown = N3.frac (77470043811) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (77470043811 : Int) * (77470043811 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6001607688078259403721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G038082E2AtanDown * q11EdgeS004G038082E2AtanDown) = N3.frac (6001607688078259403721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082E2AtanDown ^ 2) = (q11EdgeS004G038082E2AtanDown * q11EdgeS004G038082E2AtanDown) := pow_two q11EdgeS004G038082E2AtanDown
  have hBridge10 : (q11EdgeS004G038082E2AtanDown ^ 2) = N3.frac (6001607688078259403721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6001607688078259403721 : Int) * (6001607688078259403721 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (36019294841600069822066623348366766468645841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082E2AtanP1 * (q11EdgeS004G038082E2AtanDown ^ 2)) = N3.frac (36019294841600069822066623348366766468645841) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36019294841600069822066623348366766468645841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (36019294841600069822066623348366766468645841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082E2AtanP1 * (q11EdgeS004G038082E2AtanDown ^ 2)) = q11EdgeS004G038082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082E2AtanDown ^ 2) 1 q11EdgeS004G038082E2AtanP1 q11EdgeS004G038082E2AtanP2 q11EdgeS004G038082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_52d6b5d0b0ed6b45 : q11EdgeS004G038082E2AtanP3 = N3.frac (216173676840504569802206351345585188393104569897874688358986574361) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G038082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082E2AtanP3_exact : (q11EdgeS004G038082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G038082E2AtanP3 := by
  have hBridge1 : q11EdgeS004G038082E2AtanP3 = N3.frac (216173676840504569802206351345585188393104569897874688358986574361) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_52d6b5d0b0ed6b45
  have hBridge2 : q11EdgeS004G038082E2AtanP2 = N3.frac (36019294841600069822066623348366766468645841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_829271944c3c48d9
  have hBridge3 : q11EdgeS004G038082E2AtanDown = N3.frac (77470043811) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (77470043811 : Int) * (77470043811 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6001607688078259403721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G038082E2AtanDown * q11EdgeS004G038082E2AtanDown) = N3.frac (6001607688078259403721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082E2AtanDown ^ 2) = (q11EdgeS004G038082E2AtanDown * q11EdgeS004G038082E2AtanDown) := pow_two q11EdgeS004G038082E2AtanDown
  have hBridge10 : (q11EdgeS004G038082E2AtanDown ^ 2) = N3.frac (6001607688078259403721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (36019294841600069822066623348366766468645841 : Int) * (6001607688078259403721 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (216173676840504569802206351345585188393104569897874688358986574361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082E2AtanP2 * (q11EdgeS004G038082E2AtanDown ^ 2)) = N3.frac (216173676840504569802206351345585188393104569897874688358986574361) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (216173676840504569802206351345585188393104569897874688358986574361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (216173676840504569802206351345585188393104569897874688358986574361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082E2AtanP2 * (q11EdgeS004G038082E2AtanDown ^ 2)) = q11EdgeS004G038082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082E2AtanDown ^ 2) 2 q11EdgeS004G038082E2AtanP2 q11EdgeS004G038082E2AtanP3 q11EdgeS004G038082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2072b09d5be53411 : q11EdgeS004G038082E2AtanP4 = N3.frac (1297389600886117398973768312451589503485489275736471918304105767549914276669336286597281) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G038082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082E2AtanP4_exact : (q11EdgeS004G038082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G038082E2AtanP4 := by
  have hBridge1 : q11EdgeS004G038082E2AtanP4 = N3.frac (1297389600886117398973768312451589503485489275736471918304105767549914276669336286597281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2072b09d5be53411
  have hBridge2 : q11EdgeS004G038082E2AtanP3 = N3.frac (216173676840504569802206351345585188393104569897874688358986574361) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_52d6b5d0b0ed6b45
  have hBridge3 : q11EdgeS004G038082E2AtanDown = N3.frac (77470043811) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (77470043811 : Int) * (77470043811 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6001607688078259403721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G038082E2AtanDown * q11EdgeS004G038082E2AtanDown) = N3.frac (6001607688078259403721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082E2AtanDown ^ 2) = (q11EdgeS004G038082E2AtanDown * q11EdgeS004G038082E2AtanDown) := pow_two q11EdgeS004G038082E2AtanDown
  have hBridge10 : (q11EdgeS004G038082E2AtanDown ^ 2) = N3.frac (6001607688078259403721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (216173676840504569802206351345585188393104569897874688358986574361 : Int) * (6001607688078259403721 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1297389600886117398973768312451589503485489275736471918304105767549914276669336286597281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082E2AtanP3 * (q11EdgeS004G038082E2AtanDown ^ 2)) = N3.frac (1297389600886117398973768312451589503485489275736471918304105767549914276669336286597281) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1297389600886117398973768312451589503485489275736471918304105767549914276669336286597281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1297389600886117398973768312451589503485489275736471918304105767549914276669336286597281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082E2AtanP3 * (q11EdgeS004G038082E2AtanDown ^ 2)) = q11EdgeS004G038082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082E2AtanDown ^ 2) 3 q11EdgeS004G038082E2AtanP3 q11EdgeS004G038082E2AtanP4 q11EdgeS004G038082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a82ab395d87896e7 : q11EdgeS004G038082E2AtanP5 = N3.frac (7786423403110906730710704935210736257391481047922998568785105541951446789514221013896420289170259575119882601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G038082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082E2AtanP5_exact : (q11EdgeS004G038082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G038082E2AtanP5 := by
  have hBridge1 : q11EdgeS004G038082E2AtanP5 = N3.frac (7786423403110906730710704935210736257391481047922998568785105541951446789514221013896420289170259575119882601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a82ab395d87896e7
  have hBridge2 : q11EdgeS004G038082E2AtanP4 = N3.frac (1297389600886117398973768312451589503485489275736471918304105767549914276669336286597281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2072b09d5be53411
  have hBridge3 : q11EdgeS004G038082E2AtanDown = N3.frac (77470043811) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (77470043811 : Int) * (77470043811 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6001607688078259403721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G038082E2AtanDown * q11EdgeS004G038082E2AtanDown) = N3.frac (6001607688078259403721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082E2AtanDown ^ 2) = (q11EdgeS004G038082E2AtanDown * q11EdgeS004G038082E2AtanDown) := pow_two q11EdgeS004G038082E2AtanDown
  have hBridge10 : (q11EdgeS004G038082E2AtanDown ^ 2) = N3.frac (6001607688078259403721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1297389600886117398973768312451589503485489275736471918304105767549914276669336286597281 : Int) * (6001607688078259403721 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (7786423403110906730710704935210736257391481047922998568785105541951446789514221013896420289170259575119882601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082E2AtanP4 * (q11EdgeS004G038082E2AtanDown ^ 2)) = N3.frac (7786423403110906730710704935210736257391481047922998568785105541951446789514221013896420289170259575119882601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7786423403110906730710704935210736257391481047922998568785105541951446789514221013896420289170259575119882601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (7786423403110906730710704935210736257391481047922998568785105541951446789514221013896420289170259575119882601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082E2AtanP4 * (q11EdgeS004G038082E2AtanDown ^ 2)) = q11EdgeS004G038082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082E2AtanDown ^ 2) 4 q11EdgeS004G038082E2AtanP4 q11EdgeS004G038082E2AtanP5 q11EdgeS004G038082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ebf06b0f76e5d7ad : q11EdgeS004G038082E2AtanP6 = N3.frac (46731058558742901804331011620237361909282223639901817128109212333982668337770639398812553574960754913681971848014709307445782558321) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G038082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082E2AtanP6_exact : (q11EdgeS004G038082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G038082E2AtanP6 := by
  have hBridge1 : q11EdgeS004G038082E2AtanP6 = N3.frac (46731058558742901804331011620237361909282223639901817128109212333982668337770639398812553574960754913681971848014709307445782558321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ebf06b0f76e5d7ad
  have hBridge2 : q11EdgeS004G038082E2AtanP5 = N3.frac (7786423403110906730710704935210736257391481047922998568785105541951446789514221013896420289170259575119882601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a82ab395d87896e7
  have hBridge3 : q11EdgeS004G038082E2AtanDown = N3.frac (77470043811) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (77470043811 : Int) * (77470043811 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6001607688078259403721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G038082E2AtanDown * q11EdgeS004G038082E2AtanDown) = N3.frac (6001607688078259403721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082E2AtanDown ^ 2) = (q11EdgeS004G038082E2AtanDown * q11EdgeS004G038082E2AtanDown) := pow_two q11EdgeS004G038082E2AtanDown
  have hBridge10 : (q11EdgeS004G038082E2AtanDown ^ 2) = N3.frac (6001607688078259403721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7786423403110906730710704935210736257391481047922998568785105541951446789514221013896420289170259575119882601 : Int) * (6001607688078259403721 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (46731058558742901804331011620237361909282223639901817128109212333982668337770639398812553574960754913681971848014709307445782558321 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082E2AtanP5 * (q11EdgeS004G038082E2AtanDown ^ 2)) = N3.frac (46731058558742901804331011620237361909282223639901817128109212333982668337770639398812553574960754913681971848014709307445782558321) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (46731058558742901804331011620237361909282223639901817128109212333982668337770639398812553574960754913681971848014709307445782558321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (46731058558742901804331011620237361909282223639901817128109212333982668337770639398812553574960754913681971848014709307445782558321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082E2AtanP5 * (q11EdgeS004G038082E2AtanDown ^ 2)) = q11EdgeS004G038082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082E2AtanDown ^ 2) 5 q11EdgeS004G038082E2AtanP5 q11EdgeS004G038082E2AtanP6 q11EdgeS004G038082E2AtanP5_exact hBridge19
def q11EdgeS004G038082E2AtanSeries : QI := ⟨((1208422132822742989002402594463565773612994451317655084622183518753930224655625130577345511866431058208049582134535100850059140738144407010606682044978680216461 : Rat) / (5005 * 2 ^ 520)), ((1208422132838370128094742623350352965179812468296588243316705868318099008149327028011076224961098017782127017775843976443751218543221957724648861149736765572211 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS004G038082E2AtanShifted : QI := ⟨((516600498079713425538181821092686153729704051697035734563858742517301332363260666356768620661394161876574351079507348003279322481429138347155162297358047796968128858186302461 : Rat) / (477313995361328125 * 2 ^ 520)), ((516600498081203745660585761405619207050617598304848189907768566244087566939268622579966019488715426917444144651248400215169871744772178089483612944206408541256757723580611587 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G038082E2AtanPositive : QI := ⟨((516600498079713425538181821092686153729704051697035734563858742517301332363260666356768620661394161876574351079507348003279322481429138347155162297358047796968128858186302461 : Rat) / (477313995361328125 * 2 ^ 520)), ((516600498081203745660585761405619207050617598304848189907768566244087566939268622579966019488715426917444144651248400215169871744772178089483612944206408541256757723580611587 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G038082E2AtanValue : QI := ⟨((-346699115207 : Rat) / 1099511627776), ((-346699115205 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_9e238afbfc4f9308 : q11EdgeS004G038082E2AtanSeries.lo = N3.frac (1208422132822742989002402594463565773612994451317655084622183518753930224655625130577345511866431058208049582134535100850059140738144407010606682044978680216461) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G038082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a4dd938fd5d9a26c : q11EdgeS004G038082E2AtanSeries.hi = N3.frac (1208422132838370128094742623350352965179812468296588243316705868318099008149327028011076224961098017782127017775843976443751218543221957724648861149736765572211) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G038082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082E2AtanSeries_exact : atser q11EdgeS004G038082E2AtanRatio = q11EdgeS004G038082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G038082E2AtanRatio q11EdgeS004G038082E2AtanDown q11EdgeS004G038082E2AtanUp q11EdgeS004G038082E2AtanH0 q11EdgeS004G038082E2AtanP6 q11EdgeS004G038082E2AtanSeries
    q11EdgeS004G038082E2AtanDown_exact q11EdgeS004G038082E2AtanUp_exact q11EdgeS004G038082E2AtanH0_exact q11EdgeS004G038082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082E2AtanDown = N3.frac (77470043811) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G038082E2AtanUp = N3.frac (19367510953) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G038082E2AtanH0 = N3.frac (992525935364314785143038236968044108372907637249444191156556651676982870427188569419836274709382161325470277412608142956197) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_188d19d0605f8a55
  have hBridge7 : q11EdgeS004G038082E2AtanP6 = N3.frac (46731058558742901804331011620237361909282223639901817128109212333982668337770639398812553574960754913681971848014709307445782558321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ebf06b0f76e5d7ad
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (77470043811 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77470043811 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G038082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (77470043811 : Int) * (992525935364314785143038236968044108372907637249444191156556651676982870427188569419836274709382161325470277412608142956197 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (76891027696227220651026224119562576882629586583170937024297902565319329592290834758513131054182867330626052221333076558591932643946767 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G038082E2AtanDown * q11EdgeS004G038082E2AtanH0) = N3.frac (76891027696227220651026224119562576882629586583170937024297902565319329592290834758513131054182867330626052221333076558591932643946767) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (77470043811 : Int) * (46731058558742901804331011620237361909282223639901817128109212333982668337770639398812553574960754913681971848014709307445782558321 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3620257153880219119866794419765738521331156472946693660653130879106338880241773980295491226828994355768575882386568163420254243300307532601331 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G038082E2AtanDown * q11EdgeS004G038082E2AtanP6) = N3.frac (3620257153880219119866794419765738521331156472946693660653130879106338880241773980295491226828994355768575882386568163420254243300307532601331) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3620257153880219119866794419765738521331156472946693660653130879106338880241773980295491226828994355768575882386568163420254243300307532601331 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3620257153880219119866794419765738521331156472946693660653130879106338880241773980295491226828994355768575882386568163420254243300307532601331 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G038082E2AtanDown * q11EdgeS004G038082E2AtanP6) / (13 : Rat)) = N3.frac (3620257153880219119866794419765738521331156472946693660653130879106338880241773980295491226828994355768575882386568163420254243300307532601331) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((76891027696227220651026224119562576882629586583170937024297902565319329592290834758513131054182867330626052221333076558591932643946767 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3620257153880219119866794419765738521331156472946693660653130879106338880241773980295491226828994355768575882386568163420254243300307532601331 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1208422132822742989002402594463565773612994451317655084622183518753930224655625130577345511866431058208049582134535100850059140738144407010606682044978680216461 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G038082E2AtanDown * q11EdgeS004G038082E2AtanH0) - ((q11EdgeS004G038082E2AtanDown * q11EdgeS004G038082E2AtanP6) / (13 : Rat))) = N3.frac (1208422132822742989002402594463565773612994451317655084622183518753930224655625130577345511866431058208049582134535100850059140738144407010606682044978680216461) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((76891027696227220651026224119562576882629586583170937024297902565319329592290834758513131054182867330626052221333076558591932643946767 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3620257153880219119866794419765738521331156472946693660653130879106338880241773980295491226828994355768575882386568163420254243300307532601331 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1208422132822745776600411082232288071044697670936316509612667687708048927566402042458283298032395885736294240460189042653488578395630240606374023281778783241331 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G038082E2AtanDown * q11EdgeS004G038082E2AtanH0) + ((q11EdgeS004G038082E2AtanDown * q11EdgeS004G038082E2AtanP6) / (13 : Rat))) = N3.frac (1208422132822745776600411082232288071044697670936316509612667687708048927566402042458283298032395885736294240460189042653488578395630240606374023281778783241331) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((19367510953 : Int) * 1099511627776 - (77470043811 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G038082E2AtanUp - q11EdgeS004G038082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1208422132822745776600411082232288071044697670936316509612667687708048927566402042458283298032395885736294240460189042653488578395630240606374023281778783241331 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1208422132838370128094742623350352965179812468296588243316705868318099008149327028011076224961098017782127017775843976443751218543221957724648861149736765572211 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G038082E2AtanDown * q11EdgeS004G038082E2AtanH0) + ((q11EdgeS004G038082E2AtanDown * q11EdgeS004G038082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G038082E2AtanUp - q11EdgeS004G038082E2AtanDown)) = N3.frac (1208422132838370128094742623350352965179812468296588243316705868318099008149327028011076224961098017782127017775843976443751218543221957724648861149736765572211) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G038082E2AtanSeries.lo = N3.frac (1208422132822742989002402594463565773612994451317655084622183518753930224655625130577345511866431058208049582134535100850059140738144407010606682044978680216461) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9e238afbfc4f9308
  have hBridge52 : q11EdgeS004G038082E2AtanSeries.hi = N3.frac (1208422132838370128094742623350352965179812468296588243316705868318099008149327028011076224961098017782127017775843976443751218543221957724648861149736765572211) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a4dd938fd5d9a26c
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1208422132822742989002402594463565773612994451317655084622183518753930224655625130577345511866431058208049582134535100850059140738144407010606682044978680216461 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1208422132822742989002402594463565773612994451317655084622183518753930224655625130577345511866431058208049582134535100850059140738144407010606682044978680216461 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G038082E2AtanDown * q11EdgeS004G038082E2AtanH0) - ((q11EdgeS004G038082E2AtanDown * q11EdgeS004G038082E2AtanP6) / (13 : Rat))) = q11EdgeS004G038082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1208422132838370128094742623350352965179812468296588243316705868318099008149327028011076224961098017782127017775843976443751218543221957724648861149736765572211 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1208422132838370128094742623350352965179812468296588243316705868318099008149327028011076224961098017782127017775843976443751218543221957724648861149736765572211 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G038082E2AtanDown * q11EdgeS004G038082E2AtanH0) + ((q11EdgeS004G038082E2AtanDown * q11EdgeS004G038082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G038082E2AtanUp - q11EdgeS004G038082E2AtanDown)) = q11EdgeS004G038082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_69195c1d9e8ee021 : q11EdgeS004G038082E2AtanShifted.lo = N3.frac (516600498079713425538181821092686153729704051697035734563858742517301332363260666356768620661394161876574351079507348003279322481429138347155162297358047796968128858186302461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G038082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_36c99a3ebedffb47 : q11EdgeS004G038082E2AtanShifted.hi = N3.frac (516600498081203745660585761405619207050617598304848189907768566244087566939268622579966019488715426917444144651248400215169871744772178089483612944206408541256757723580611587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G038082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082E2AtanShifted_exact : atanS q11EdgeS004G038082E2AtanReduced = q11EdgeS004G038082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G038082E2AtanReduced q11EdgeS004G038082E2AtanRatio q11EdgeS004G038082E2AtanIndex q11EdgeS004G038082E2AtanSeries q11EdgeS004G038082E2AtanShifted
    q11EdgeS004G038082E2AtanIndex_exact q11EdgeS004G038082E2AtanRatio_exact q11EdgeS004G038082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G038082E2AtanSeries.lo = N3.frac (1208422132822742989002402594463565773612994451317655084622183518753930224655625130577345511866431058208049582134535100850059140738144407010606682044978680216461) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9e238afbfc4f9308
  have hBridge9 : q11EdgeS004G038082E2AtanSeries.hi = N3.frac (1208422132838370128094742623350352965179812468296588243316705868318099008149327028011076224961098017782127017775843976443751218543221957724648861149736765572211) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a4dd938fd5d9a26c
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1208422132822742989002402594463565773612994451317655084622183518753930224655625130577345511866431058208049582134535100850059140738144407010606682044978680216461 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (516600498079713425538181821092686153729704051697035734563858742517301332363260666356768620661394161876574351079507348003279322481429138347155162297358047796968128858186302461 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G038082E2AtanSeries.lo) = N3.frac (516600498079713425538181821092686153729704051697035734563858742517301332363260666356768620661394161876574351079507348003279322481429138347155162297358047796968128858186302461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1208422132838370128094742623350352965179812468296588243316705868318099008149327028011076224961098017782127017775843976443751218543221957724648861149736765572211 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (516600498081203745660585761405619207050617598304848189907768566244087566939268622579966019488715426917444144651248400215169871744772178089483612944206408541256757723580611587 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G038082E2AtanSeries.hi) = N3.frac (516600498081203745660585761405619207050617598304848189907768566244087566939268622579966019488715426917444144651248400215169871744772178089483612944206408541256757723580611587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G038082E2AtanShifted.lo = N3.frac (516600498079713425538181821092686153729704051697035734563858742517301332363260666356768620661394161876574351079507348003279322481429138347155162297358047796968128858186302461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_69195c1d9e8ee021
  have hBridge21 : q11EdgeS004G038082E2AtanShifted.hi = N3.frac (516600498081203745660585761405619207050617598304848189907768566244087566939268622579966019488715426917444144651248400215169871744772178089483612944206408541256757723580611587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_36c99a3ebedffb47
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (516600498079713425538181821092686153729704051697035734563858742517301332363260666356768620661394161876574351079507348003279322481429138347155162297358047796968128858186302461 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (516600498079713425538181821092686153729704051697035734563858742517301332363260666356768620661394161876574351079507348003279322481429138347155162297358047796968128858186302461 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G038082E2AtanSeries.lo) = q11EdgeS004G038082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (516600498081203745660585761405619207050617598304848189907768566244087566939268622579966019488715426917444144651248400215169871744772178089483612944206408541256757723580611587 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (516600498081203745660585761405619207050617598304848189907768566244087566939268622579966019488715426917444144651248400215169871744772178089483612944206408541256757723580611587 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G038082E2AtanSeries.hi) = q11EdgeS004G038082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G038082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_f4358b01c290f101 : q11EdgeS004G038082E2AtanPositive.lo = N3.frac (516600498079713425538181821092686153729704051697035734563858742517301332363260666356768620661394161876574351079507348003279322481429138347155162297358047796968128858186302461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G038082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8da25671679af3ab : q11EdgeS004G038082E2AtanPositive.hi = N3.frac (516600498081203745660585761405619207050617598304848189907768566244087566939268622579966019488715426917444144651248400215169871744772178089483612944206408541256757723580611587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G038082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082E2AtanPositive_exact : atanP q11EdgeS004G038082E2AtanMagnitude = q11EdgeS004G038082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G038082E2AtanMagnitude q11EdgeS004G038082E2AtanReduced q11EdgeS004G038082E2AtanShifted q11EdgeS004G038082E2AtanPositive
    q11EdgeS004G038082E2AtanReduced_exact q11EdgeS004G038082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082E2AtanMagnitude = N3.frac (95896923617435416519) (293977863770000000000) := rfl
  have hInt5 : 0 < (293977863770000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293977863769999999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (95896923617435416519 : Int) * 1 ≤ (1 : Int) * 293977863770000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 198080940152564583481 rfl
  have hBridge8 : q11EdgeS004G038082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G038082E2AtanShifted.lo = N3.frac (516600498079713425538181821092686153729704051697035734563858742517301332363260666356768620661394161876574351079507348003279322481429138347155162297358047796968128858186302461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_69195c1d9e8ee021
  have hBridge10 : q11EdgeS004G038082E2AtanShifted.hi = N3.frac (516600498081203745660585761405619207050617598304848189907768566244087566939268622579966019488715426917444144651248400215169871744772178089483612944206408541256757723580611587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_36c99a3ebedffb47
  have hBridge11 : q11EdgeS004G038082E2AtanPositive.lo = N3.frac (516600498079713425538181821092686153729704051697035734563858742517301332363260666356768620661394161876574351079507348003279322481429138347155162297358047796968128858186302461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f4358b01c290f101
  have hBridge12 : q11EdgeS004G038082E2AtanPositive.hi = N3.frac (516600498081203745660585761405619207050617598304848189907768566244087566939268622579966019488715426917444144651248400215169871744772178089483612944206408541256757723580611587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8da25671679af3ab
  have hInt13 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (516600498079713425538181821092686153729704051697035734563858742517301332363260666356768620661394161876574351079507348003279322481429138347155162297358047796968128858186302461 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (516600498079713425538181821092686153729704051697035734563858742517301332363260666356768620661394161876574351079507348003279322481429138347155162297358047796968128858186302461 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G038082E2AtanShifted.lo = q11EdgeS004G038082E2AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt19 : (516600498081203745660585761405619207050617598304848189907768566244087566939268622579966019488715426917444144651248400215169871744772178089483612944206408541256757723580611587 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (516600498081203745660585761405619207050617598304848189907768566244087566939268622579966019488715426917444144651248400215169871744772178089483612944206408541256757723580611587 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G038082E2AtanShifted.hi = q11EdgeS004G038082E2AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G038082E2AtanValue_exact : atanI q11EdgeS004G038082E2AtanArgument = q11EdgeS004G038082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G038082E2AtanArgument q11EdgeS004G038082E2AtanMagnitude q11EdgeS004G038082E2AtanPositive q11EdgeS004G038082E2AtanValue
    q11EdgeS004G038082E2AtanMagnitude_exact q11EdgeS004G038082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082E2AtanArgument = N3.frac (-95896923617435416519) (293977863770000000000) := rfl
  have hInt5 : 0 < (293977863770000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293977863769999999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (-95896923617435416519 : Int) * 1 < (0 : Int) * 293977863770000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 95896923617435416518 rfl
  have hBridge8 : q11EdgeS004G038082E2AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G038082E2AtanPositive.lo = N3.frac (516600498079713425538181821092686153729704051697035734563858742517301332363260666356768620661394161876574351079507348003279322481429138347155162297358047796968128858186302461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f4358b01c290f101
  have hBridge10 : q11EdgeS004G038082E2AtanPositive.hi = N3.frac (516600498081203745660585761405619207050617598304848189907768566244087566939268622579966019488715426917444144651248400215169871744772178089483612944206408541256757723580611587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8da25671679af3ab
  have hBridge11 : (-q11EdgeS004G038082E2AtanPositive.hi) = N3.frac (-516600498081203745660585761405619207050617598304848189907768566244087566939268622579966019488715426917444144651248400215169871744772178089483612944206408541256757723580611587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (516600498081203745660585761405619207050617598304848189907768566244087566939268622579966019488715426917444144651248400215169871744772178089483612944206408541256757723580611587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : (-346699115207 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (-516600498081203745660585761405619207050617598304848189907768566244087566939268622579966019488715426917444144651248400215169871744772178089483612944206408541256757723580611587 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 833680147521949362902856908797410088678909767124842853647215471882162873536732424381345757991217983908722903892841719792637831946130497543206156798949078585821494824023359488 rfl
  have hInt14 : (-516600498081203745660585761405619207050617598304848189907768566244087566939268622579966019488715426917444144651248400215169871744772178089483612944206408541256757723580611587 : Int) * 1099511627776 < ((-346699115207 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 804651851730069643038744534464803287005519576919711073489171857849952091563807190337730923217897046745295881513002095747475404955085141679984771259533609414178505175976640511 rfl
  have hBridge15 : (rdn (-q11EdgeS004G038082E2AtanPositive.hi)) = N3.frac (-346699115207) 1099511627776 := root129_rdn_cert (-346699115207 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS004G038082E2AtanPositive.lo) = N3.frac (-516600498079713425538181821092686153729704051697035734563858742517301332363260666356768620661394161876574351079507348003279322481429138347155162297358047796968128858186302461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (516600498079713425538181821092686153729704051697035734563858742517301332363260666356768620661394161876574351079507348003279322481429138347155162297358047796968128858186302461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((-346699115205 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (-516600498079713425538181821092686153729704051697035734563858742517301332363260666356768620661394161876574351079507348003279322481429138347155162297358047796968128858186302461 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 833972451961614336630623747326652847119596276789889100506787614006329051330913965659346743568372850188809470345780987141547909612329237472336474930515609542658318039215243263 rfl
  have hInt19 : (-516600498079713425538181821092686153729704051697035734563858742517301332363260666356768620661394161876574351079507348003279322481429138347155162297358047796968128858186302461 : Int) * 1099511627776 ≤ (-346699115205 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 804359547290404669310977695935560528564833067254664826629599715725785913769625649059729937640742180465209315060062828398565327288886401750854453127967078457341681960784756736 rfl
  have hBridge20 : (rup (-q11EdgeS004G038082E2AtanPositive.lo)) = N3.frac (-346699115205) 1099511627776 := root129_rup_cert (-346699115205 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS004G038082E2AtanValue.lo = N3.frac (-346699115207) (1099511627776) := rfl
  have hBridge22 : q11EdgeS004G038082E2AtanValue.hi = N3.frac (-346699115205) (1099511627776) := rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-346699115207 : Int) * 1099511627776 = (-346699115207 : Int) * 1099511627776 := rfl
  have hBridge26 : (rdn (-q11EdgeS004G038082E2AtanPositive.hi)) = q11EdgeS004G038082E2AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (-346699115205 : Int) * 1099511627776 = (-346699115205 : Int) * 1099511627776 := rfl
  have hBridge30 : (rup (-q11EdgeS004G038082E2AtanPositive.lo)) = q11EdgeS004G038082E2AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS004G038082E2 : EV := ⟨⟨((-21422112089 : Rat) / 1099511627776), ((-10711056043 : Rat) / 549755813888)⟩, ⟨((199537708579 : Rat) / 2199023255552), ((199537708581 : Rat) / 2199023255552)⟩, ⟨((-346699115207 : Rat) / 1099511627776), ((-346699115205 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G038082E2AtU_exact : edge q11EdgeS004G038082E2U q11EdgeS004G038082Y = q11EdgeS004G038082E2 := by
  refine q11Edge082_exact q11EdgeS004G038082E2U q11EdgeS004G038082Y q11EdgeS004G038082E2LogArgument q11EdgeS004G038082E2AtanArgument q11EdgeS004G038082E2LogValue q11EdgeS004G038082E2AtanValue q11EdgeS004G038082E2
    q11EdgeS004G038082E2LogArgument_exact q11EdgeS004G038082E2AtanArgument_exact q11EdgeS004G038082E2LogValue_exact q11EdgeS004G038082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082E2U = N3.frac (-95896923617435416519) (282400206314498845000) := rfl
  have hBridge5 : q11EdgeS004G038082Y = N3.frac (58795572754000000) (56480041262899769) := rfl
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
  have hInt16 : 0 < (282400206314498845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 282400206314498844999 rfl
  have hInt17 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt18 : (-95896923617435416519 : Int) * 1 < (0 : Int) * 282400206314498845000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 95896923617435416518 rfl
  have hBridge19 : q11EdgeS004G038082E2U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (56480041262899769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56480041262899768 rfl
  have hInt22 : (0 : Int) * 56480041262899769 ≤ (58795572754000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58795572754000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G038082E2LogValue.lo = N3.frac (199537708579) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G038082E2LogValue.hi = N3.frac (199537708581) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (199537708579 : Int) * (2199023255552 : Int) = (199537708579 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082E2LogValue.lo) = N3.frac (199537708579) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (199537708581 : Int) * (2199023255552 : Int) = (199537708581 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082E2LogValue.hi) = N3.frac (199537708581) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G038082E2AtanValue.lo = N3.frac (-346699115207) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G038082E2AtanValue.hi = N3.frac (-346699115205) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((199537708581 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1999485546971 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082E2LogValue.hi) - (1 : Rat)) = N3.frac (-1999485546971) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (621004621058265717711243837440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (-95896923617435416519 : Int) * (-1999485546971 : Int) * (621004621058265717711243837440000 : Int) = (191744512772044061750759923813949 : Int) * 282400206314498845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G038082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082E2LogValue.hi) - (1 : Rat))) = N3.frac (191744512772044061750759923813949) (621004621058265717711243837440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (56480041262899769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (485159860201770091961909248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (58795572754000000 : Int) * (-346699115207 : Int) * (485159860201770091961909248 : Int) = (-159252914467973408359984375 : Int) * 56480041262899769 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G038082Y * q11EdgeS004G038082E2AtanValue.lo) = N3.frac (-159252914467973408359984375) (485159860201770091961909248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (621004621058265717711243837440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (485159860201770091961909248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (621004621058265717711243837440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((191744512772044061750759923813949 : Int) * 485159860201770091961909248 + (-159252914467973408359984375 : Int) * 621004621058265717711243837440000) * (621004621058265717711243837440000 : Int) = (-12099217746961900950020076186051 : Int) * 621004621058265717711243837440000 * 485159860201770091961909248 := rfl
  have hBridge57 : ((q11EdgeS004G038082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082E2AtanValue.lo)) = N3.frac (-12099217746961900950020076186051) (621004621058265717711243837440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((199537708579 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1999485546973 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082E2LogValue.lo) - (1 : Rat)) = N3.frac (-1999485546973) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (621004621058265717711243837440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (-95896923617435416519 : Int) * (-1999485546973 : Int) * (621004621058265717711243837440000 : Int) = (191744512772235855597994794646987 : Int) * 282400206314498845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G038082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082E2LogValue.lo) - (1 : Rat))) = N3.frac (191744512772235855597994794646987) (621004621058265717711243837440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (56480041262899769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (485159860201770091961909248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (58795572754000000 : Int) * (-346699115205 : Int) * (485159860201770091961909248 : Int) = (-159252914467054727535703125 : Int) * 56480041262899769 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G038082Y * q11EdgeS004G038082E2AtanValue.hi) = N3.frac (-159252914467054727535703125) (485159860201770091961909248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (621004621058265717711243837440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (485159860201770091961909248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (6977580011890626041699368960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((191744512772235855597994794646987 : Int) * 485159860201770091961909248 + (-159252914467054727535703125 : Int) * 621004621058265717711243837440000) * (6977580011890626041699368960000 : Int) = (-135946266804429164580957363517 : Int) * 621004621058265717711243837440000 * 485159860201770091961909248 := rfl
  have hBridge77 : ((q11EdgeS004G038082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082E2AtanValue.hi)) = N3.frac (-135946266804429164580957363517) (6977580011890626041699368960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (621004621058265717711243837440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-21422112089 : Int) * 621004621058265717711243837440000 ≤ (-12099217746961900950020076186051 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 318791012544443234045705976807424 rfl
  have hInt80 : (-12099217746961900950020076186051 : Int) * 1099511627776 < ((-21422112089 : Int)+1) * 621004621058265717711243837440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 302213608513822483665537860632575 rfl
  have hBridge81 : (rdn ((q11EdgeS004G038082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082E2AtanValue.lo))) = N3.frac (-21422112089) 1099511627776 := root129_rdn_cert (-21422112089 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (6977580011890626041699368960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-21422112086 : Int)-1) * 6977580011890626041699368960000 < (-135946266804429164580957363517 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6523479254988782125258593271807 rfl
  have hInt84 : (-135946266804429164580957363517 : Int) * 1099511627776 ≤ (-21422112086 : Int) * 6977580011890626041699368960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 454100756901843916440775688192 rfl
  have hBridge85 : (rup ((q11EdgeS004G038082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082E2AtanValue.hi))) = N3.frac (-21422112086) 1099511627776 := root129_rup_cert (-21422112086 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G038082E2.g.lo = N3.frac (-21422112089) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-21422112089 : Int) * 1099511627776 = (-21422112089 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G038082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082E2AtanValue.lo))) = q11EdgeS004G038082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G038082E2.g.hi = N3.frac (-10711056043) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-21422112086 : Int) * 549755813888 = (-10711056043 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G038082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082E2AtanValue.hi))) = q11EdgeS004G038082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G038082E2.l.lo = N3.frac (199537708579) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (199537708579 : Int) * 2199023255552 = (199537708579 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082E2LogValue.lo) = q11EdgeS004G038082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G038082E2.l.hi = N3.frac (199537708581) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (199537708581 : Int) * 2199023255552 = (199537708581 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082E2LogValue.hi) = q11EdgeS004G038082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G038082E2.a.lo = N3.frac (-346699115207) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (-346699115207 : Int) * 1099511627776 = (-346699115207 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G038082E2AtanValue.lo = q11EdgeS004G038082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G038082E2.a.hi = N3.frac (-346699115205) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (-346699115205 : Int) * 1099511627776 = (-346699115205 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G038082E2AtanValue.hi = q11EdgeS004G038082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G038082E2_exact : edge (q11EdgeS004G038082X - 2) q11EdgeS004G038082Y = q11EdgeS004G038082E2 := by
  rw [q11EdgeS004G038082E2U_exact]
  exact q11EdgeS004G038082E2AtU_exact

end Li2Lean.P0.Q11Data
end
