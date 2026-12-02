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
def q11EdgeS004G038082P08U : Rat := ((115903231118438717231 : Rat) / 282400206314498845000)
def q11EdgeS004G038082P08LogArgument : Rat := ((99856543370466899632064276461324776307361 : Rat) / 79749876526471513328433663506334025000000)
def q11EdgeS004G038082P08AtanArgument : Rat := ((115903231118438717231 : Rat) / 293977863770000000000)
theorem q11EdgeS004G038082P08U_exact : q11EdgeS004G038082X - pinnedEdge 8 = q11EdgeS004G038082P08U := by
  have hBridge1 : q11EdgeS004G038082X = N3.frac (468903489011562273481) (282400206314498845000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((468903489011562273481 : Int) * 32 - (40 : Int) * 282400206314498845000) * (282400206314498845000 : Int) = (115903231118438717231 : Int) * 282400206314498845000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G038082X - pinnedEdge 8) = N3.frac (115903231118438717231) (282400206314498845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G038082P08U = N3.frac (115903231118438717231) (282400206314498845000) := rfl
  have hInt9 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (115903231118438717231 : Int) * 282400206314498845000 = (115903231118438717231 : Int) * 282400206314498845000 := rfl
  have hBridge12 : (q11EdgeS004G038082X - pinnedEdge 8) = q11EdgeS004G038082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G038082P08LogArgument_exact : q11EdgeS004G038082P08U ^ 2 + q11EdgeS004G038082Y ^ 2 = q11EdgeS004G038082P08LogArgument := by
  have hBridge1 : q11EdgeS004G038082P08U = N3.frac (115903231118438717231) (282400206314498845000) := rfl
  have hInt2 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (115903231118438717231 : Int) * (115903231118438717231 : Int) * (79749876526471513328433663506334025000000 : Int) = (13433558983694221019164276461324776307361 : Int) * 282400206314498845000 * 282400206314498845000 := rfl
  have hBridge6 : (q11EdgeS004G038082P08U * q11EdgeS004G038082P08U) = N3.frac (13433558983694221019164276461324776307361) (79749876526471513328433663506334025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P08U ^ 2) = (q11EdgeS004G038082P08U * q11EdgeS004G038082P08U) := pow_two q11EdgeS004G038082P08U
  have hBridge8 : (q11EdgeS004G038082P08U ^ 2) = N3.frac (13433558983694221019164276461324776307361) (79749876526471513328433663506334025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((13433558983694221019164276461324776307361 : Int) * 3189995061058860533137346540253361 + (3456919375470907144516000000000000 : Int) * 79749876526471513328433663506334025000000) * (79749876526471513328433663506334025000000 : Int) = (99856543370466899632064276461324776307361 : Int) * 79749876526471513328433663506334025000000 * 3189995061058860533137346540253361 := rfl
  have hBridge21 : ((q11EdgeS004G038082P08U ^ 2) + (q11EdgeS004G038082Y ^ 2)) = N3.frac (99856543370466899632064276461324776307361) (79749876526471513328433663506334025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G038082P08LogArgument = N3.frac (99856543370466899632064276461324776307361) (79749876526471513328433663506334025000000) := rfl
  have hInt23 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (99856543370466899632064276461324776307361 : Int) * 79749876526471513328433663506334025000000 = (99856543370466899632064276461324776307361 : Int) * 79749876526471513328433663506334025000000 := rfl
  have hBridge26 : ((q11EdgeS004G038082P08U ^ 2) + (q11EdgeS004G038082Y ^ 2)) = q11EdgeS004G038082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G038082P08AtanArgument_exact : q11EdgeS004G038082P08U / q11EdgeS004G038082Y = q11EdgeS004G038082P08AtanArgument := by
  have hBridge1 : q11EdgeS004G038082P08U = N3.frac (115903231118438717231) (282400206314498845000) := rfl
  have hBridge2 : q11EdgeS004G038082Y = N3.frac (58795572754000000) (56480041262899769) := rfl
  have hInt3 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (56480041262899769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (58795572754000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (115903231118438717231 : Int) * 56480041262899769 * (293977863770000000000 : Int) = (115903231118438717231 : Int) * 282400206314498845000 * (58795572754000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G038082P08U / q11EdgeS004G038082Y) = N3.frac (115903231118438717231) (293977863770000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G038082P08AtanArgument = N3.frac (115903231118438717231) (293977863770000000000) := rfl
  have hInt10 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (115903231118438717231 : Int) * 293977863770000000000 = (115903231118438717231 : Int) * 293977863770000000000 := rfl
  have hBridge13 : (q11EdgeS004G038082P08U / q11EdgeS004G038082Y) = q11EdgeS004G038082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G038082P08LogK : Int := 0
def q11EdgeS004G038082P08LogDown : Rat := ((688361131875 : Rat) / 549755813888)
def q11EdgeS004G038082P08LogUp : Rat := ((1376722263751 : Rat) / 1099511627776)
def q11EdgeS004G038082P08LogY : Rat := ((138605317987 : Rat) / 1238116945763)
theorem q11EdgeS004G038082P08LogK_exact : logRed q11EdgeS004G038082P08LogArgument = q11EdgeS004G038082P08LogK := by
  have hBridge1 : q11EdgeS004G038082P08LogArgument = N3.frac (99856543370466899632064276461324776307361) (79749876526471513328433663506334025000000) := rfl
  have hInt2 : (79749876526471513328433663506334025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (19474023695094192315602700653082933166241 : Int) * 99856543370466899632064276461324776307361 + (-24383845798948616386018012131534217796397 : Int) * 79749876526471513328433663506334025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G038082P08LogArgument.num = (99856543370466899632064276461324776307361 : Int) ∧ q11EdgeS004G038082P08LogArgument.den = (79749876526471513328433663506334025000000 : Nat) := N3.canonical hInt2 (19474023695094192315602700653082933166241) (-24383845798948616386018012131534217796397) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 99856543370466899632064276461324776307361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (99856543370466899632064276461324776307361 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 99856543370466899632064276461324776307361 = 136 := N3.log2 hInt5 hInt6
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
  have hInt21 : (99856543370466899632064276461324776307361 : Int) * 1 * (159499753052943026656867327012668050000000 : Int) = (99856543370466899632064276461324776307361 : Int) * 79749876526471513328433663506334025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G038082P08LogArgument / pow2z (1 : Int)) = N3.frac (99856543370466899632064276461324776307361) (159499753052943026656867327012668050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (99856543370466899632064276461324776307361 : Int) * 3 ≤ (4 : Int) * 159499753052943026656867327012668050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 338429382100371407731276478666697871077917 rfl
  have hBridge42 : (q11EdgeS004G038082P08LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (159499753052943026656867327012668050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 159499753052943026656867327012668049999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (99856543370466899632064276461324776307361 : Int) * 3 < (2 : Int) * 159499753052943026656867327012668050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19429875994485354417541824641361771077916 rfl
  have hBridge46 : (q11EdgeS004G038082P08LogArgument / pow2z (1 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 135 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G038082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G038082P08LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 99856543370466899632064276461324776307361 : Int) - (Nat.log2 79749876526471513328433663506334025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS004G038082P08LogArgument 1 he hBridge42 hBridge46
theorem q11EdgeS004G038082P08LogDown_exact : rdn (q11EdgeS004G038082P08LogArgument / pow2z q11EdgeS004G038082P08LogK) = q11EdgeS004G038082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G038082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G038082P08LogK]
  have hBridge8 : pow2z q11EdgeS004G038082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P08LogArgument = N3.frac (99856543370466899632064276461324776307361) (79749876526471513328433663506334025000000) := rfl
  have hInt10 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (99856543370466899632064276461324776307361 : Int) * 1 * (79749876526471513328433663506334025000000 : Int) = (99856543370466899632064276461324776307361 : Int) * 79749876526471513328433663506334025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082P08LogArgument / pow2z q11EdgeS004G038082P08LogK) = N3.frac (99856543370466899632064276461324776307361) (79749876526471513328433663506334025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (79749876526471513328433663506334025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1376722263750 : Int) * 79749876526471513328433663506334025000000 ≤ (99856543370466899632064276461324776307361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39953590169517630904944545456477850859136 rfl
  have hInt18 : (99856543370466899632064276461324776307361 : Int) * 1099511627776 < ((1376722263750 : Int)+1) * 79749876526471513328433663506334025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39796286356953882423489118049856174140863 rfl
  have hBridge19 : (rdn (q11EdgeS004G038082P08LogArgument / pow2z q11EdgeS004G038082P08LogK)) = N3.frac (1376722263750) 1099511627776 := root129_rdn_cert (1376722263750 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G038082P08LogDown = N3.frac (688361131875) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1376722263750 : Int) * 549755813888 = (688361131875 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G038082P08LogArgument / pow2z q11EdgeS004G038082P08LogK)) = q11EdgeS004G038082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G038082P08LogUp_exact : rup (q11EdgeS004G038082P08LogArgument / pow2z q11EdgeS004G038082P08LogK) = q11EdgeS004G038082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G038082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G038082P08LogK]
  have hBridge8 : pow2z q11EdgeS004G038082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P08LogArgument = N3.frac (99856543370466899632064276461324776307361) (79749876526471513328433663506334025000000) := rfl
  have hInt10 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (99856543370466899632064276461324776307361 : Int) * 1 * (79749876526471513328433663506334025000000 : Int) = (99856543370466899632064276461324776307361 : Int) * 79749876526471513328433663506334025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082P08LogArgument / pow2z q11EdgeS004G038082P08LogK) = N3.frac (99856543370466899632064276461324776307361) (79749876526471513328433663506334025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (79749876526471513328433663506334025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1376722263751 : Int)-1) * 79749876526471513328433663506334025000000 < (99856543370466899632064276461324776307361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39953590169517630904944545456477850859135 rfl
  have hInt18 : (99856543370466899632064276461324776307361 : Int) * 1099511627776 ≤ (1376722263751 : Int) * 79749876526471513328433663506334025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39796286356953882423489118049856174140864 rfl
  have hBridge19 : (rup (q11EdgeS004G038082P08LogArgument / pow2z q11EdgeS004G038082P08LogK)) = N3.frac (1376722263751) 1099511627776 := root129_rup_cert (1376722263751 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G038082P08LogUp = N3.frac (1376722263751) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1376722263751 : Int) * 1099511627776 = (1376722263751 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G038082P08LogArgument / pow2z q11EdgeS004G038082P08LogK)) = q11EdgeS004G038082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G038082P08LogY_exact : logCoordinate q11EdgeS004G038082P08LogDown = q11EdgeS004G038082P08LogY := by
  have hBridge1 : q11EdgeS004G038082P08LogDown = N3.frac (688361131875) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((688361131875 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (138605317987 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G038082P08LogDown - (1 : Rat)) = N3.frac (138605317987) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((688361131875 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1238116945763 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G038082P08LogDown + (1 : Rat)) = N3.frac (1238116945763) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1238116945763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1238116945763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (138605317987 : Int) * 549755813888 * (1238116945763 : Int) = (138605317987 : Int) * 549755813888 * (1238116945763 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G038082P08LogDown - (1 : Rat)) / (q11EdgeS004G038082P08LogDown + (1 : Rat))) = N3.frac (138605317987) (1238116945763) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G038082P08LogDown = ((q11EdgeS004G038082P08LogDown - (1 : Rat)) / (q11EdgeS004G038082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G038082P08LogDown = N3.frac (138605317987) (1238116945763) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G038082P08LogY = N3.frac (138605317987) (1238116945763) := rfl
  have hInt23 : (1238116945763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1238116945763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (138605317987 : Int) * 1238116945763 = (138605317987 : Int) * 1238116945763 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G038082P08LogDown = q11EdgeS004G038082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G038082P08LogH0 : Rat := ((29453987967084918708308789478900315657830304452678980854939244264370364268108716685355833546299037282989265081364200833513292 : Rat) / 29330530357444353327556344150152686338956596583247563444211706293345027860522151255150475152157255142028931307120128393156785)
def q11EdgeS004G038082P08LogH1 : Rat := ((6426256807306219011634559128386080436329686691629187558514965531951602664463380126656610129655640003 : Rat) / 19133595156986983537154344530245225587078471346404444249621759732927315828284433535643166243113428265)
def q11EdgeS004G038082P08LogH2 : Rat := ((2518903822496359519770602046964593903746992523916685728878814479428730423392 : Rat) / 12481685778264751770202220689303300415931156707081506173428600661592949833185)
def q11EdgeS004G038082P08LogH3 : Rat := ((234929538718396935227478965048490616183406577250079 : Rat) / 1628470536656526653245682335596771231459226834360773)
def q11EdgeS004G038082P08LogH4 : Rat := ((17035172192808990791763380 : Rat) / 151760423567164448881564731)
def q11EdgeS004G038082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G038082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G038082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G038082P08LogP1 : Rat := ((19211434174277385732169 : Rat) / 1532933571385499483652169)
def q11EdgeS004G038082P08LogP2 : Rat := ((369079203032593017744820018331222932201444561 : Rat) / 2349885334280702241335760946027086914082578404561)
def q11EdgeS004G038082P08LogP3 : Rat := ((7090540814155419241898170531045506800899251365963688360552447782809 : Rat) / 3602218117825325186205547096480028980066711892375615057266551417487142809)
def q11EdgeS004G038082P08LogP4 : Rat := ((136219458111174019026308364293980452258040969072116090760755139916166936300325615156482721 : Rat) / 5521961084267527716350460181888953993384840215412538022978862837785661133704021222407840185602721)
def q11EdgeS004G038082P08LogP5 : Rat := ((2616971152758555374506779145927200325100958284033098580060124159429439095825932653250519908693193737071382351849 : Rat) / 8464799525957966328299089220823286100708974482899729709729208165467540508087200939437366566279150113139662714897583951849)
def q11EdgeS004G038082P08LogP6 : Rat := ((50275769037203795551943989105372642172435456934572332750537991163005482391206363978968200037934962104228698164476881359210580035930481 : Rat) / 12975975368389028366013202136659435628673212230058858368501297839571099398500770594700250767971246637434262705741946800103755327277928822360410481)
theorem q11EdgeS004G038082P08LogH6_exact : hsum (q11EdgeS004G038082P08LogY ^ 2) 6 0 = q11EdgeS004G038082P08LogH6 := by
  have hBridge1 : q11EdgeS004G038082P08LogY = N3.frac (138605317987) (1238116945763) := rfl
  have hInt2 : (1238116945763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1238116945763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1532933571385499483652169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (138605317987 : Int) * (138605317987 : Int) * (1532933571385499483652169 : Int) = (19211434174277385732169 : Int) * 1238116945763 * 1238116945763 := rfl
  have hBridge6 : (q11EdgeS004G038082P08LogY * q11EdgeS004G038082P08LogY) = N3.frac (19211434174277385732169) (1532933571385499483652169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P08LogY ^ 2) = (q11EdgeS004G038082P08LogY * q11EdgeS004G038082P08LogY) := pow_two q11EdgeS004G038082P08LogY
  have hBridge8 : (q11EdgeS004G038082P08LogY ^ 2) = N3.frac (19211434174277385732169) (1532933571385499483652169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G038082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G038082P08LogH5_exact : hsum (q11EdgeS004G038082P08LogY ^ 2) 5 1 = q11EdgeS004G038082P08LogH5 := by
  have hBridge1 : q11EdgeS004G038082P08LogY = N3.frac (138605317987) (1238116945763) := rfl
  have hInt2 : (1238116945763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1238116945763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1532933571385499483652169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (138605317987 : Int) * (138605317987 : Int) * (1532933571385499483652169 : Int) = (19211434174277385732169 : Int) * 1238116945763 * 1238116945763 := rfl
  have hBridge6 : (q11EdgeS004G038082P08LogY * q11EdgeS004G038082P08LogY) = N3.frac (19211434174277385732169) (1532933571385499483652169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P08LogY ^ 2) = (q11EdgeS004G038082P08LogY * q11EdgeS004G038082P08LogY) := pow_two q11EdgeS004G038082P08LogY
  have hBridge8 : (q11EdgeS004G038082P08LogY ^ 2) = N3.frac (19211434174277385732169) (1532933571385499483652169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1532933571385499483652169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19211434174277385732169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1532933571385499483652169 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G038082P08LogY ^ 2) * q11EdgeS004G038082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G038082P08LogY ^ 2) * q11EdgeS004G038082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G038082P08LogY ^ 2) * q11EdgeS004G038082P08LogH6)) = q11EdgeS004G038082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082P08LogY ^ 2) 5 0 q11EdgeS004G038082P08LogH6 q11EdgeS004G038082P08LogH5 q11EdgeS004G038082P08LogH6_exact hBridge32
theorem q11EdgeS004G038082P08LogH4_exact : hsum (q11EdgeS004G038082P08LogY ^ 2) 4 2 = q11EdgeS004G038082P08LogH4 := by
  have hBridge1 : q11EdgeS004G038082P08LogY = N3.frac (138605317987) (1238116945763) := rfl
  have hInt2 : (1238116945763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1238116945763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1532933571385499483652169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (138605317987 : Int) * (138605317987 : Int) * (1532933571385499483652169 : Int) = (19211434174277385732169 : Int) * 1238116945763 * 1238116945763 := rfl
  have hBridge6 : (q11EdgeS004G038082P08LogY * q11EdgeS004G038082P08LogY) = N3.frac (19211434174277385732169) (1532933571385499483652169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P08LogY ^ 2) = (q11EdgeS004G038082P08LogY * q11EdgeS004G038082P08LogY) := pow_two q11EdgeS004G038082P08LogY
  have hBridge8 : (q11EdgeS004G038082P08LogY ^ 2) = N3.frac (19211434174277385732169) (1532933571385499483652169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P08LogH4 = N3.frac (17035172192808990791763380) (151760423567164448881564731) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1532933571385499483652169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16862269285240494320173859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19211434174277385732169 : Int) * (1 : Int) * (16862269285240494320173859 : Int) = (19211434174277385732169 : Int) * 1532933571385499483652169 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G038082P08LogY ^ 2) * q11EdgeS004G038082P08LogH5) = N3.frac (19211434174277385732169) (16862269285240494320173859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16862269285240494320173859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (151760423567164448881564731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16862269285240494320173859 + (19211434174277385732169 : Int) * 9) * (151760423567164448881564731 : Int) = (17035172192808990791763380 : Int) * 9 * 16862269285240494320173859 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G038082P08LogY ^ 2) * q11EdgeS004G038082P08LogH5)) = N3.frac (17035172192808990791763380) (151760423567164448881564731) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (151760423567164448881564731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (151760423567164448881564731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17035172192808990791763380 : Int) * 151760423567164448881564731 = (17035172192808990791763380 : Int) * 151760423567164448881564731 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G038082P08LogY ^ 2) * q11EdgeS004G038082P08LogH5)) = q11EdgeS004G038082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082P08LogY ^ 2) 4 1 q11EdgeS004G038082P08LogH5 q11EdgeS004G038082P08LogH4 q11EdgeS004G038082P08LogH5_exact hBridge32
theorem q11EdgeS004G038082P08LogH3_exact : hsum (q11EdgeS004G038082P08LogY ^ 2) 3 3 = q11EdgeS004G038082P08LogH3 := by
  have hBridge1 : q11EdgeS004G038082P08LogY = N3.frac (138605317987) (1238116945763) := rfl
  have hInt2 : (1238116945763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1238116945763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1532933571385499483652169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (138605317987 : Int) * (138605317987 : Int) * (1532933571385499483652169 : Int) = (19211434174277385732169 : Int) * 1238116945763 * 1238116945763 := rfl
  have hBridge6 : (q11EdgeS004G038082P08LogY * q11EdgeS004G038082P08LogY) = N3.frac (19211434174277385732169) (1532933571385499483652169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P08LogY ^ 2) = (q11EdgeS004G038082P08LogY * q11EdgeS004G038082P08LogY) := pow_two q11EdgeS004G038082P08LogY
  have hBridge8 : (q11EdgeS004G038082P08LogY ^ 2) = N3.frac (19211434174277385732169) (1532933571385499483652169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P08LogH3 = N3.frac (234929538718396935227478965048490616183406577250079) (1628470536656526653245682335596771231459226834360773) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082P08LogH4 = N3.frac (17035172192808990791763380) (151760423567164448881564731) := rfl
  have hInt19 : (1532933571385499483652169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (151760423567164448881564731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (232638648093789521892240333656681604494175262051539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19211434174277385732169 : Int) * (17035172192808990791763380 : Int) * (232638648093789521892240333656681604494175262051539 : Int) = (327270089229630476462661627401287384175902171220 : Int) * 1532933571385499483652169 * 151760423567164448881564731 := rfl
  have hBridge23 : ((q11EdgeS004G038082P08LogY ^ 2) * q11EdgeS004G038082P08LogH4) = N3.frac (327270089229630476462661627401287384175902171220) (232638648093789521892240333656681604494175262051539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (232638648093789521892240333656681604494175262051539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1628470536656526653245682335596771231459226834360773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 232638648093789521892240333656681604494175262051539 + (327270089229630476462661627401287384175902171220 : Int) * 7) * (1628470536656526653245682335596771231459226834360773 : Int) = (234929538718396935227478965048490616183406577250079 : Int) * 7 * 232638648093789521892240333656681604494175262051539 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G038082P08LogY ^ 2) * q11EdgeS004G038082P08LogH4)) = N3.frac (234929538718396935227478965048490616183406577250079) (1628470536656526653245682335596771231459226834360773) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1628470536656526653245682335596771231459226834360773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1628470536656526653245682335596771231459226834360773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (234929538718396935227478965048490616183406577250079 : Int) * 1628470536656526653245682335596771231459226834360773 = (234929538718396935227478965048490616183406577250079 : Int) * 1628470536656526653245682335596771231459226834360773 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G038082P08LogY ^ 2) * q11EdgeS004G038082P08LogH4)) = q11EdgeS004G038082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082P08LogY ^ 2) 3 2 q11EdgeS004G038082P08LogH4 q11EdgeS004G038082P08LogH3 q11EdgeS004G038082P08LogH4_exact hBridge32
theorem q11EdgeS004G038082P08LogH2_exact : hsum (q11EdgeS004G038082P08LogY ^ 2) 2 4 = q11EdgeS004G038082P08LogH2 := by
  have hBridge1 : q11EdgeS004G038082P08LogY = N3.frac (138605317987) (1238116945763) := rfl
  have hInt2 : (1238116945763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1238116945763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1532933571385499483652169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (138605317987 : Int) * (138605317987 : Int) * (1532933571385499483652169 : Int) = (19211434174277385732169 : Int) * 1238116945763 * 1238116945763 := rfl
  have hBridge6 : (q11EdgeS004G038082P08LogY * q11EdgeS004G038082P08LogY) = N3.frac (19211434174277385732169) (1532933571385499483652169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P08LogY ^ 2) = (q11EdgeS004G038082P08LogY * q11EdgeS004G038082P08LogY) := pow_two q11EdgeS004G038082P08LogY
  have hBridge8 : (q11EdgeS004G038082P08LogY ^ 2) = N3.frac (19211434174277385732169) (1532933571385499483652169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P08LogH2 = N3.frac (2518903822496359519770602046964593903746992523916685728878814479428730423392) (12481685778264751770202220689303300415931156707081506173428600661592949833185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082P08LogH3 = N3.frac (234929538718396935227478965048490616183406577250079) (1628470536656526653245682335596771231459226834360773) := rfl
  have hInt19 : (1532933571385499483652169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1628470536656526653245682335596771231459226834360773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2496337155652950354040444137860660083186231341416301234685720132318589966637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19211434174277385732169 : Int) * (234929538718396935227478965048490616183406577250079 : Int) * (2496337155652950354040444137860660083186231341416301234685720132318589966637 : Int) = (4513333368681833146031581820786764112152236500076898838618869422028091351 : Int) * 1532933571385499483652169 * 1628470536656526653245682335596771231459226834360773 := rfl
  have hBridge23 : ((q11EdgeS004G038082P08LogY ^ 2) * q11EdgeS004G038082P08LogH3) = N3.frac (4513333368681833146031581820786764112152236500076898838618869422028091351) (2496337155652950354040444137860660083186231341416301234685720132318589966637) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2496337155652950354040444137860660083186231341416301234685720132318589966637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12481685778264751770202220689303300415931156707081506173428600661592949833185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2496337155652950354040444137860660083186231341416301234685720132318589966637 + (4513333368681833146031581820786764112152236500076898838618869422028091351 : Int) * 5) * (12481685778264751770202220689303300415931156707081506173428600661592949833185 : Int) = (2518903822496359519770602046964593903746992523916685728878814479428730423392 : Int) * 5 * 2496337155652950354040444137860660083186231341416301234685720132318589966637 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G038082P08LogY ^ 2) * q11EdgeS004G038082P08LogH3)) = N3.frac (2518903822496359519770602046964593903746992523916685728878814479428730423392) (12481685778264751770202220689303300415931156707081506173428600661592949833185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12481685778264751770202220689303300415931156707081506173428600661592949833185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12481685778264751770202220689303300415931156707081506173428600661592949833185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2518903822496359519770602046964593903746992523916685728878814479428730423392 : Int) * 12481685778264751770202220689303300415931156707081506173428600661592949833185 = (2518903822496359519770602046964593903746992523916685728878814479428730423392 : Int) * 12481685778264751770202220689303300415931156707081506173428600661592949833185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G038082P08LogY ^ 2) * q11EdgeS004G038082P08LogH3)) = q11EdgeS004G038082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082P08LogY ^ 2) 2 3 q11EdgeS004G038082P08LogH3 q11EdgeS004G038082P08LogH2 q11EdgeS004G038082P08LogH3_exact hBridge32
theorem q11EdgeS004G038082P08LogH1_exact : hsum (q11EdgeS004G038082P08LogY ^ 2) 1 5 = q11EdgeS004G038082P08LogH1 := by
  have hBridge1 : q11EdgeS004G038082P08LogY = N3.frac (138605317987) (1238116945763) := rfl
  have hInt2 : (1238116945763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1238116945763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1532933571385499483652169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (138605317987 : Int) * (138605317987 : Int) * (1532933571385499483652169 : Int) = (19211434174277385732169 : Int) * 1238116945763 * 1238116945763 := rfl
  have hBridge6 : (q11EdgeS004G038082P08LogY * q11EdgeS004G038082P08LogY) = N3.frac (19211434174277385732169) (1532933571385499483652169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P08LogY ^ 2) = (q11EdgeS004G038082P08LogY * q11EdgeS004G038082P08LogY) := pow_two q11EdgeS004G038082P08LogY
  have hBridge8 : (q11EdgeS004G038082P08LogY ^ 2) = N3.frac (19211434174277385732169) (1532933571385499483652169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P08LogH1 = N3.frac (6426256807306219011634559128386080436329686691629187558514965531951602664463380126656610129655640003) (19133595156986983537154344530245225587078471346404444249621759732927315828284433535643166243113428265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082P08LogH2 = N3.frac (2518903822496359519770602046964593903746992523916685728878814479428730423392) (12481685778264751770202220689303300415931156707081506173428600661592949833185) := rfl
  have hInt19 : (1532933571385499483652169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12481685778264751770202220689303300415931156707081506173428600661592949833185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19133595156986983537154344530245225587078471346404444249621759732927315828284433535643166243113428265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19211434174277385732169 : Int) * (2518903822496359519770602046964593903746992523916685728878814479428730423392 : Int) * (19133595156986983537154344530245225587078471346404444249621759732927315828284433535643166243113428265 : Int) = (48391754977224499249777618304338573970196242827706141974378954309164055035235614775554715284497248 : Int) * 1532933571385499483652169 * 12481685778264751770202220689303300415931156707081506173428600661592949833185 := rfl
  have hBridge23 : ((q11EdgeS004G038082P08LogY ^ 2) * q11EdgeS004G038082P08LogH2) = N3.frac (48391754977224499249777618304338573970196242827706141974378954309164055035235614775554715284497248) (19133595156986983537154344530245225587078471346404444249621759732927315828284433535643166243113428265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19133595156986983537154344530245225587078471346404444249621759732927315828284433535643166243113428265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19133595156986983537154344530245225587078471346404444249621759732927315828284433535643166243113428265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19133595156986983537154344530245225587078471346404444249621759732927315828284433535643166243113428265 + (48391754977224499249777618304338573970196242827706141974378954309164055035235614775554715284497248 : Int) * 3) * (19133595156986983537154344530245225587078471346404444249621759732927315828284433535643166243113428265 : Int) = (6426256807306219011634559128386080436329686691629187558514965531951602664463380126656610129655640003 : Int) * 3 * 19133595156986983537154344530245225587078471346404444249621759732927315828284433535643166243113428265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G038082P08LogY ^ 2) * q11EdgeS004G038082P08LogH2)) = N3.frac (6426256807306219011634559128386080436329686691629187558514965531951602664463380126656610129655640003) (19133595156986983537154344530245225587078471346404444249621759732927315828284433535643166243113428265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19133595156986983537154344530245225587078471346404444249621759732927315828284433535643166243113428265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19133595156986983537154344530245225587078471346404444249621759732927315828284433535643166243113428265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6426256807306219011634559128386080436329686691629187558514965531951602664463380126656610129655640003 : Int) * 19133595156986983537154344530245225587078471346404444249621759732927315828284433535643166243113428265 = (6426256807306219011634559128386080436329686691629187558514965531951602664463380126656610129655640003 : Int) * 19133595156986983537154344530245225587078471346404444249621759732927315828284433535643166243113428265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G038082P08LogY ^ 2) * q11EdgeS004G038082P08LogH2)) = q11EdgeS004G038082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082P08LogY ^ 2) 1 4 q11EdgeS004G038082P08LogH2 q11EdgeS004G038082P08LogH1 q11EdgeS004G038082P08LogH2_exact hBridge32
theorem q11EdgeS004G038082P08LogH0_exact : hsum (q11EdgeS004G038082P08LogY ^ 2) 0 6 = q11EdgeS004G038082P08LogH0 := by
  have hBridge1 : q11EdgeS004G038082P08LogY = N3.frac (138605317987) (1238116945763) := rfl
  have hInt2 : (1238116945763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1238116945763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1532933571385499483652169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (138605317987 : Int) * (138605317987 : Int) * (1532933571385499483652169 : Int) = (19211434174277385732169 : Int) * 1238116945763 * 1238116945763 := rfl
  have hBridge6 : (q11EdgeS004G038082P08LogY * q11EdgeS004G038082P08LogY) = N3.frac (19211434174277385732169) (1532933571385499483652169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P08LogY ^ 2) = (q11EdgeS004G038082P08LogY * q11EdgeS004G038082P08LogY) := pow_two q11EdgeS004G038082P08LogY
  have hBridge8 : (q11EdgeS004G038082P08LogY ^ 2) = N3.frac (19211434174277385732169) (1532933571385499483652169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P08LogH0 = N3.frac (29453987967084918708308789478900315657830304452678980854939244264370364268108716685355833546299037282989265081364200833513292) (29330530357444353327556344150152686338956596583247563444211706293345027860522151255150475152157255142028931307120128393156785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082P08LogH1 = N3.frac (6426256807306219011634559128386080436329686691629187558514965531951602664463380126656610129655640003) (19133595156986983537154344530245225587078471346404444249621759732927315828284433535643166243113428265) := rfl
  have hInt19 : (1532933571385499483652169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19133595156986983537154344530245225587078471346404444249621759732927315828284433535643166243113428265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29330530357444353327556344150152686338956596583247563444211706293345027860522151255150475152157255142028931307120128393156785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19211434174277385732169 : Int) * (6426256807306219011634559128386080436329686691629187558514965531951602664463380126656610129655640003 : Int) * (29330530357444353327556344150152686338956596583247563444211706293345027860522151255150475152157255142028931307120128393156785 : Int) = (123457609640565380752445328747629318873707869431417410727537971025336407586565430205358394141782140960333774244072440356507 : Int) * 1532933571385499483652169 * 19133595156986983537154344530245225587078471346404444249621759732927315828284433535643166243113428265 := rfl
  have hBridge23 : ((q11EdgeS004G038082P08LogY ^ 2) * q11EdgeS004G038082P08LogH1) = N3.frac (123457609640565380752445328747629318873707869431417410727537971025336407586565430205358394141782140960333774244072440356507) (29330530357444353327556344150152686338956596583247563444211706293345027860522151255150475152157255142028931307120128393156785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29330530357444353327556344150152686338956596583247563444211706293345027860522151255150475152157255142028931307120128393156785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29330530357444353327556344150152686338956596583247563444211706293345027860522151255150475152157255142028931307120128393156785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 29330530357444353327556344150152686338956596583247563444211706293345027860522151255150475152157255142028931307120128393156785 + (123457609640565380752445328747629318873707869431417410727537971025336407586565430205358394141782140960333774244072440356507 : Int) * 1) * (29330530357444353327556344150152686338956596583247563444211706293345027860522151255150475152157255142028931307120128393156785 : Int) = (29453987967084918708308789478900315657830304452678980854939244264370364268108716685355833546299037282989265081364200833513292 : Int) * 1 * 29330530357444353327556344150152686338956596583247563444211706293345027860522151255150475152157255142028931307120128393156785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G038082P08LogY ^ 2) * q11EdgeS004G038082P08LogH1)) = N3.frac (29453987967084918708308789478900315657830304452678980854939244264370364268108716685355833546299037282989265081364200833513292) (29330530357444353327556344150152686338956596583247563444211706293345027860522151255150475152157255142028931307120128393156785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29330530357444353327556344150152686338956596583247563444211706293345027860522151255150475152157255142028931307120128393156785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29330530357444353327556344150152686338956596583247563444211706293345027860522151255150475152157255142028931307120128393156785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (29453987967084918708308789478900315657830304452678980854939244264370364268108716685355833546299037282989265081364200833513292 : Int) * 29330530357444353327556344150152686338956596583247563444211706293345027860522151255150475152157255142028931307120128393156785 = (29453987967084918708308789478900315657830304452678980854939244264370364268108716685355833546299037282989265081364200833513292 : Int) * 29330530357444353327556344150152686338956596583247563444211706293345027860522151255150475152157255142028931307120128393156785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G038082P08LogY ^ 2) * q11EdgeS004G038082P08LogH1)) = q11EdgeS004G038082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082P08LogY ^ 2) 0 5 q11EdgeS004G038082P08LogH1 q11EdgeS004G038082P08LogH0 q11EdgeS004G038082P08LogH1_exact hBridge32
theorem q11EdgeS004G038082P08LogP0_exact : (q11EdgeS004G038082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G038082P08LogP0 := by
  have hBridge1 : q11EdgeS004G038082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G038082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G038082P08LogP1_exact : (q11EdgeS004G038082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G038082P08LogP1 := by
  have hBridge1 : q11EdgeS004G038082P08LogP1 = N3.frac (19211434174277385732169) (1532933571385499483652169) := rfl
  have hBridge2 : q11EdgeS004G038082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G038082P08LogY = N3.frac (138605317987) (1238116945763) := rfl
  have hInt4 : (1238116945763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1238116945763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1532933571385499483652169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (138605317987 : Int) * (138605317987 : Int) * (1532933571385499483652169 : Int) = (19211434174277385732169 : Int) * 1238116945763 * 1238116945763 := rfl
  have hBridge8 : (q11EdgeS004G038082P08LogY * q11EdgeS004G038082P08LogY) = N3.frac (19211434174277385732169) (1532933571385499483652169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P08LogY ^ 2) = (q11EdgeS004G038082P08LogY * q11EdgeS004G038082P08LogY) := pow_two q11EdgeS004G038082P08LogY
  have hBridge10 : (q11EdgeS004G038082P08LogY ^ 2) = N3.frac (19211434174277385732169) (1532933571385499483652169) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1532933571385499483652169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1532933571385499483652169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (19211434174277385732169 : Int) * (1532933571385499483652169 : Int) = (19211434174277385732169 : Int) * 1 * 1532933571385499483652169 := rfl
  have hBridge15 : (q11EdgeS004G038082P08LogP0 * (q11EdgeS004G038082P08LogY ^ 2)) = N3.frac (19211434174277385732169) (1532933571385499483652169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1532933571385499483652169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1532933571385499483652169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19211434174277385732169 : Int) * 1532933571385499483652169 = (19211434174277385732169 : Int) * 1532933571385499483652169 := rfl
  have hBridge19 : (q11EdgeS004G038082P08LogP0 * (q11EdgeS004G038082P08LogY ^ 2)) = q11EdgeS004G038082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P08LogY ^ 2) 0 q11EdgeS004G038082P08LogP0 q11EdgeS004G038082P08LogP1 q11EdgeS004G038082P08LogP0_exact hBridge19
theorem q11EdgeS004G038082P08LogP2_exact : (q11EdgeS004G038082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G038082P08LogP2 := by
  have hBridge1 : q11EdgeS004G038082P08LogP2 = N3.frac (369079203032593017744820018331222932201444561) (2349885334280702241335760946027086914082578404561) := rfl
  have hBridge2 : q11EdgeS004G038082P08LogP1 = N3.frac (19211434174277385732169) (1532933571385499483652169) := rfl
  have hBridge3 : q11EdgeS004G038082P08LogY = N3.frac (138605317987) (1238116945763) := rfl
  have hInt4 : (1238116945763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1238116945763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1532933571385499483652169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (138605317987 : Int) * (138605317987 : Int) * (1532933571385499483652169 : Int) = (19211434174277385732169 : Int) * 1238116945763 * 1238116945763 := rfl
  have hBridge8 : (q11EdgeS004G038082P08LogY * q11EdgeS004G038082P08LogY) = N3.frac (19211434174277385732169) (1532933571385499483652169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P08LogY ^ 2) = (q11EdgeS004G038082P08LogY * q11EdgeS004G038082P08LogY) := pow_two q11EdgeS004G038082P08LogY
  have hBridge10 : (q11EdgeS004G038082P08LogY ^ 2) = N3.frac (19211434174277385732169) (1532933571385499483652169) := hBridge9.trans hBridge8
  have hInt11 : (1532933571385499483652169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1532933571385499483652169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2349885334280702241335760946027086914082578404561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19211434174277385732169 : Int) * (19211434174277385732169 : Int) * (2349885334280702241335760946027086914082578404561 : Int) = (369079203032593017744820018331222932201444561 : Int) * 1532933571385499483652169 * 1532933571385499483652169 := rfl
  have hBridge15 : (q11EdgeS004G038082P08LogP1 * (q11EdgeS004G038082P08LogY ^ 2)) = N3.frac (369079203032593017744820018331222932201444561) (2349885334280702241335760946027086914082578404561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2349885334280702241335760946027086914082578404561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2349885334280702241335760946027086914082578404561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (369079203032593017744820018331222932201444561 : Int) * 2349885334280702241335760946027086914082578404561 = (369079203032593017744820018331222932201444561 : Int) * 2349885334280702241335760946027086914082578404561 := rfl
  have hBridge19 : (q11EdgeS004G038082P08LogP1 * (q11EdgeS004G038082P08LogY ^ 2)) = q11EdgeS004G038082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P08LogY ^ 2) 1 q11EdgeS004G038082P08LogP1 q11EdgeS004G038082P08LogP2 q11EdgeS004G038082P08LogP1_exact hBridge19
theorem q11EdgeS004G038082P08LogP3_exact : (q11EdgeS004G038082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G038082P08LogP3 := by
  have hBridge1 : q11EdgeS004G038082P08LogP3 = N3.frac (7090540814155419241898170531045506800899251365963688360552447782809) (3602218117825325186205547096480028980066711892375615057266551417487142809) := rfl
  have hBridge2 : q11EdgeS004G038082P08LogP2 = N3.frac (369079203032593017744820018331222932201444561) (2349885334280702241335760946027086914082578404561) := rfl
  have hBridge3 : q11EdgeS004G038082P08LogY = N3.frac (138605317987) (1238116945763) := rfl
  have hInt4 : (1238116945763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1238116945763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1532933571385499483652169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (138605317987 : Int) * (138605317987 : Int) * (1532933571385499483652169 : Int) = (19211434174277385732169 : Int) * 1238116945763 * 1238116945763 := rfl
  have hBridge8 : (q11EdgeS004G038082P08LogY * q11EdgeS004G038082P08LogY) = N3.frac (19211434174277385732169) (1532933571385499483652169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P08LogY ^ 2) = (q11EdgeS004G038082P08LogY * q11EdgeS004G038082P08LogY) := pow_two q11EdgeS004G038082P08LogY
  have hBridge10 : (q11EdgeS004G038082P08LogY ^ 2) = N3.frac (19211434174277385732169) (1532933571385499483652169) := hBridge9.trans hBridge8
  have hInt11 : (2349885334280702241335760946027086914082578404561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1532933571385499483652169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3602218117825325186205547096480028980066711892375615057266551417487142809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (369079203032593017744820018331222932201444561 : Int) * (19211434174277385732169 : Int) * (3602218117825325186205547096480028980066711892375615057266551417487142809 : Int) = (7090540814155419241898170531045506800899251365963688360552447782809 : Int) * 2349885334280702241335760946027086914082578404561 * 1532933571385499483652169 := rfl
  have hBridge15 : (q11EdgeS004G038082P08LogP2 * (q11EdgeS004G038082P08LogY ^ 2)) = N3.frac (7090540814155419241898170531045506800899251365963688360552447782809) (3602218117825325186205547096480028980066711892375615057266551417487142809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3602218117825325186205547096480028980066711892375615057266551417487142809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3602218117825325186205547096480028980066711892375615057266551417487142809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7090540814155419241898170531045506800899251365963688360552447782809 : Int) * 3602218117825325186205547096480028980066711892375615057266551417487142809 = (7090540814155419241898170531045506800899251365963688360552447782809 : Int) * 3602218117825325186205547096480028980066711892375615057266551417487142809 := rfl
  have hBridge19 : (q11EdgeS004G038082P08LogP2 * (q11EdgeS004G038082P08LogY ^ 2)) = q11EdgeS004G038082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P08LogY ^ 2) 2 q11EdgeS004G038082P08LogP2 q11EdgeS004G038082P08LogP3 q11EdgeS004G038082P08LogP2_exact hBridge19
theorem q11EdgeS004G038082P08LogP4_exact : (q11EdgeS004G038082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G038082P08LogP4 := by
  have hBridge1 : q11EdgeS004G038082P08LogP4 = N3.frac (136219458111174019026308364293980452258040969072116090760755139916166936300325615156482721) (5521961084267527716350460181888953993384840215412538022978862837785661133704021222407840185602721) := rfl
  have hBridge2 : q11EdgeS004G038082P08LogP3 = N3.frac (7090540814155419241898170531045506800899251365963688360552447782809) (3602218117825325186205547096480028980066711892375615057266551417487142809) := rfl
  have hBridge3 : q11EdgeS004G038082P08LogY = N3.frac (138605317987) (1238116945763) := rfl
  have hInt4 : (1238116945763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1238116945763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1532933571385499483652169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (138605317987 : Int) * (138605317987 : Int) * (1532933571385499483652169 : Int) = (19211434174277385732169 : Int) * 1238116945763 * 1238116945763 := rfl
  have hBridge8 : (q11EdgeS004G038082P08LogY * q11EdgeS004G038082P08LogY) = N3.frac (19211434174277385732169) (1532933571385499483652169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P08LogY ^ 2) = (q11EdgeS004G038082P08LogY * q11EdgeS004G038082P08LogY) := pow_two q11EdgeS004G038082P08LogY
  have hBridge10 : (q11EdgeS004G038082P08LogY ^ 2) = N3.frac (19211434174277385732169) (1532933571385499483652169) := hBridge9.trans hBridge8
  have hInt11 : (3602218117825325186205547096480028980066711892375615057266551417487142809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1532933571385499483652169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5521961084267527716350460181888953993384840215412538022978862837785661133704021222407840185602721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7090540814155419241898170531045506800899251365963688360552447782809 : Int) * (19211434174277385732169 : Int) * (5521961084267527716350460181888953993384840215412538022978862837785661133704021222407840185602721 : Int) = (136219458111174019026308364293980452258040969072116090760755139916166936300325615156482721 : Int) * 3602218117825325186205547096480028980066711892375615057266551417487142809 * 1532933571385499483652169 := rfl
  have hBridge15 : (q11EdgeS004G038082P08LogP3 * (q11EdgeS004G038082P08LogY ^ 2)) = N3.frac (136219458111174019026308364293980452258040969072116090760755139916166936300325615156482721) (5521961084267527716350460181888953993384840215412538022978862837785661133704021222407840185602721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5521961084267527716350460181888953993384840215412538022978862837785661133704021222407840185602721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5521961084267527716350460181888953993384840215412538022978862837785661133704021222407840185602721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (136219458111174019026308364293980452258040969072116090760755139916166936300325615156482721 : Int) * 5521961084267527716350460181888953993384840215412538022978862837785661133704021222407840185602721 = (136219458111174019026308364293980452258040969072116090760755139916166936300325615156482721 : Int) * 5521961084267527716350460181888953993384840215412538022978862837785661133704021222407840185602721 := rfl
  have hBridge19 : (q11EdgeS004G038082P08LogP3 * (q11EdgeS004G038082P08LogY ^ 2)) = q11EdgeS004G038082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P08LogY ^ 2) 3 q11EdgeS004G038082P08LogP3 q11EdgeS004G038082P08LogP4 q11EdgeS004G038082P08LogP3_exact hBridge19
theorem q11EdgeS004G038082P08LogP5_exact : (q11EdgeS004G038082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G038082P08LogP5 := by
  have hBridge1 : q11EdgeS004G038082P08LogP5 = N3.frac (2616971152758555374506779145927200325100958284033098580060124159429439095825932653250519908693193737071382351849) (8464799525957966328299089220823286100708974482899729709729208165467540508087200939437366566279150113139662714897583951849) := rfl
  have hBridge2 : q11EdgeS004G038082P08LogP4 = N3.frac (136219458111174019026308364293980452258040969072116090760755139916166936300325615156482721) (5521961084267527716350460181888953993384840215412538022978862837785661133704021222407840185602721) := rfl
  have hBridge3 : q11EdgeS004G038082P08LogY = N3.frac (138605317987) (1238116945763) := rfl
  have hInt4 : (1238116945763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1238116945763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1532933571385499483652169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (138605317987 : Int) * (138605317987 : Int) * (1532933571385499483652169 : Int) = (19211434174277385732169 : Int) * 1238116945763 * 1238116945763 := rfl
  have hBridge8 : (q11EdgeS004G038082P08LogY * q11EdgeS004G038082P08LogY) = N3.frac (19211434174277385732169) (1532933571385499483652169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P08LogY ^ 2) = (q11EdgeS004G038082P08LogY * q11EdgeS004G038082P08LogY) := pow_two q11EdgeS004G038082P08LogY
  have hBridge10 : (q11EdgeS004G038082P08LogY ^ 2) = N3.frac (19211434174277385732169) (1532933571385499483652169) := hBridge9.trans hBridge8
  have hInt11 : (5521961084267527716350460181888953993384840215412538022978862837785661133704021222407840185602721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1532933571385499483652169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8464799525957966328299089220823286100708974482899729709729208165467540508087200939437366566279150113139662714897583951849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (136219458111174019026308364293980452258040969072116090760755139916166936300325615156482721 : Int) * (19211434174277385732169 : Int) * (8464799525957966328299089220823286100708974482899729709729208165467540508087200939437366566279150113139662714897583951849 : Int) = (2616971152758555374506779145927200325100958284033098580060124159429439095825932653250519908693193737071382351849 : Int) * 5521961084267527716350460181888953993384840215412538022978862837785661133704021222407840185602721 * 1532933571385499483652169 := rfl
  have hBridge15 : (q11EdgeS004G038082P08LogP4 * (q11EdgeS004G038082P08LogY ^ 2)) = N3.frac (2616971152758555374506779145927200325100958284033098580060124159429439095825932653250519908693193737071382351849) (8464799525957966328299089220823286100708974482899729709729208165467540508087200939437366566279150113139662714897583951849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8464799525957966328299089220823286100708974482899729709729208165467540508087200939437366566279150113139662714897583951849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8464799525957966328299089220823286100708974482899729709729208165467540508087200939437366566279150113139662714897583951849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2616971152758555374506779145927200325100958284033098580060124159429439095825932653250519908693193737071382351849 : Int) * 8464799525957966328299089220823286100708974482899729709729208165467540508087200939437366566279150113139662714897583951849 = (2616971152758555374506779145927200325100958284033098580060124159429439095825932653250519908693193737071382351849 : Int) * 8464799525957966328299089220823286100708974482899729709729208165467540508087200939437366566279150113139662714897583951849 := rfl
  have hBridge19 : (q11EdgeS004G038082P08LogP4 * (q11EdgeS004G038082P08LogY ^ 2)) = q11EdgeS004G038082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P08LogY ^ 2) 4 q11EdgeS004G038082P08LogP4 q11EdgeS004G038082P08LogP5 q11EdgeS004G038082P08LogP4_exact hBridge19
theorem q11EdgeS004G038082P08LogP6_exact : (q11EdgeS004G038082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G038082P08LogP6 := by
  have hBridge1 : q11EdgeS004G038082P08LogP6 = N3.frac (50275769037203795551943989105372642172435456934572332750537991163005482391206363978968200037934962104228698164476881359210580035930481) (12975975368389028366013202136659435628673212230058858368501297839571099398500770594700250767971246637434262705741946800103755327277928822360410481) := rfl
  have hBridge2 : q11EdgeS004G038082P08LogP5 = N3.frac (2616971152758555374506779145927200325100958284033098580060124159429439095825932653250519908693193737071382351849) (8464799525957966328299089220823286100708974482899729709729208165467540508087200939437366566279150113139662714897583951849) := rfl
  have hBridge3 : q11EdgeS004G038082P08LogY = N3.frac (138605317987) (1238116945763) := rfl
  have hInt4 : (1238116945763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1238116945763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1532933571385499483652169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (138605317987 : Int) * (138605317987 : Int) * (1532933571385499483652169 : Int) = (19211434174277385732169 : Int) * 1238116945763 * 1238116945763 := rfl
  have hBridge8 : (q11EdgeS004G038082P08LogY * q11EdgeS004G038082P08LogY) = N3.frac (19211434174277385732169) (1532933571385499483652169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P08LogY ^ 2) = (q11EdgeS004G038082P08LogY * q11EdgeS004G038082P08LogY) := pow_two q11EdgeS004G038082P08LogY
  have hBridge10 : (q11EdgeS004G038082P08LogY ^ 2) = N3.frac (19211434174277385732169) (1532933571385499483652169) := hBridge9.trans hBridge8
  have hInt11 : (8464799525957966328299089220823286100708974482899729709729208165467540508087200939437366566279150113139662714897583951849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1532933571385499483652169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12975975368389028366013202136659435628673212230058858368501297839571099398500770594700250767971246637434262705741946800103755327277928822360410481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2616971152758555374506779145927200325100958284033098580060124159429439095825932653250519908693193737071382351849 : Int) * (19211434174277385732169 : Int) * (12975975368389028366013202136659435628673212230058858368501297839571099398500770594700250767971246637434262705741946800103755327277928822360410481 : Int) = (50275769037203795551943989105372642172435456934572332750537991163005482391206363978968200037934962104228698164476881359210580035930481 : Int) * 8464799525957966328299089220823286100708974482899729709729208165467540508087200939437366566279150113139662714897583951849 * 1532933571385499483652169 := rfl
  have hBridge15 : (q11EdgeS004G038082P08LogP5 * (q11EdgeS004G038082P08LogY ^ 2)) = N3.frac (50275769037203795551943989105372642172435456934572332750537991163005482391206363978968200037934962104228698164476881359210580035930481) (12975975368389028366013202136659435628673212230058858368501297839571099398500770594700250767971246637434262705741946800103755327277928822360410481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12975975368389028366013202136659435628673212230058858368501297839571099398500770594700250767971246637434262705741946800103755327277928822360410481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12975975368389028366013202136659435628673212230058858368501297839571099398500770594700250767971246637434262705741946800103755327277928822360410481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (50275769037203795551943989105372642172435456934572332750537991163005482391206363978968200037934962104228698164476881359210580035930481 : Int) * 12975975368389028366013202136659435628673212230058858368501297839571099398500770594700250767971246637434262705741946800103755327277928822360410481 = (50275769037203795551943989105372642172435456934572332750537991163005482391206363978968200037934962104228698164476881359210580035930481 : Int) * 12975975368389028366013202136659435628673212230058858368501297839571099398500770594700250767971246637434262705741946800103755327277928822360410481 := rfl
  have hBridge19 : (q11EdgeS004G038082P08LogP5 * (q11EdgeS004G038082P08LogY ^ 2)) = q11EdgeS004G038082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P08LogY ^ 2) 5 q11EdgeS004G038082P08LogP5 q11EdgeS004G038082P08LogP6 q11EdgeS004G038082P08LogP5_exact hBridge19
def q11EdgeS004G038082P08LogPositive : QI := ⟨((482838927 : Rat) / 2147483648), ((61803382657 : Rat) / 274877906944)⟩
theorem q11EdgeS004G038082P08LogPositive_exact : logPos q11EdgeS004G038082P08LogArgument q11EdgeS004G038082P08LogK = q11EdgeS004G038082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G038082P08LogArgument q11EdgeS004G038082P08LogK q11EdgeS004G038082P08LogDown q11EdgeS004G038082P08LogUp q11EdgeS004G038082P08LogY q11EdgeS004G038082P08LogH0 q11EdgeS004G038082P08LogP6 q11EdgeS004G038082P08LogPositive
    q11EdgeS004G038082P08LogDown_exact q11EdgeS004G038082P08LogUp_exact q11EdgeS004G038082P08LogY_exact q11EdgeS004G038082P08LogH0_exact q11EdgeS004G038082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082P08LogDown = N3.frac (688361131875) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G038082P08LogUp = N3.frac (1376722263751) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G038082P08LogY = N3.frac (138605317987) (1238116945763) := rfl
  have hBridge7 : q11EdgeS004G038082P08LogH0 = N3.frac (29453987967084918708308789478900315657830304452678980854939244264370364268108716685355833546299037282989265081364200833513292) (29330530357444353327556344150152686338956596583247563444211706293345027860522151255150475152157255142028931307120128393156785) := rfl
  have hBridge8 : q11EdgeS004G038082P08LogP6 = N3.frac (50275769037203795551943989105372642172435456934572332750537991163005482391206363978968200037934962104228698164476881359210580035930481) (12975975368389028366013202136659435628673212230058858368501297839571099398500770594700250767971246637434262705741946800103755327277928822360410481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (688361131875 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 688361131874 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G038082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1238116945763 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1238116945762 rfl
  have hInt15 : (0 : Int) * 1238116945763 ≤ (138605317987 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 138605317987 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G038082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1238116945763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29330530357444353327556344150152686338956596583247563444211706293345027860522151255150475152157255142028931307120128393156785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (36314626663767955412144686723481155880098675525871794623258966637087151627431828274433223218367163437130387204954504701475695514200451955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (138605317987 : Int) * (29453987967084918708308789478900315657830304452678980854939244264370364268108716685355833546299037282989265081364200833513292 : Int) * (36314626663767955412144686723481155880098675525871794623258966637087151627431828274433223218367163437130387204954504701475695514200451955 : Int) = (4082479368163076846997185064710018278828244435148592135429939070828520233720231199260237934930219949600695592509920484287240284051183204 : Int) * 1238116945763 * 29330530357444353327556344150152686338956596583247563444211706293345027860522151255150475152157255142028931307120128393156785 := rfl
  have hBridge21 : (q11EdgeS004G038082P08LogY * q11EdgeS004G038082P08LogH0) = N3.frac (4082479368163076846997185064710018278828244435148592135429939070828520233720231199260237934930219949600695592509920484287240284051183204) (36314626663767955412144686723481155880098675525871794623258966637087151627431828274433223218367163437130387204954504701475695514200451955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (36314626663767955412144686723481155880098675525871794623258966637087151627431828274433223218367163437130387204954504701475695514200451955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (36314626663767955412144686723481155880098675525871794623258966637087151627431828274433223218367163437130387204954504701475695514200451955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (4082479368163076846997185064710018278828244435148592135429939070828520233720231199260237934930219949600695592509920484287240284051183204 : Int) * (36314626663767955412144686723481155880098675525871794623258966637087151627431828274433223218367163437130387204954504701475695514200451955 : Int) = (8164958736326153693994370129420036557656488870297184270859878141657040467440462398520475869860439899201391185019840968574480568102366408 : Int) * 1 * 36314626663767955412144686723481155880098675525871794623258966637087151627431828274433223218367163437130387204954504701475695514200451955 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G038082P08LogY * q11EdgeS004G038082P08LogH0)) = N3.frac (8164958736326153693994370129420036557656488870297184270859878141657040467440462398520475869860439899201391185019840968574480568102366408) (36314626663767955412144686723481155880098675525871794623258966637087151627431828274433223218367163437130387204954504701475695514200451955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1238116945763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (12975975368389028366013202136659435628673212230058858368501297839571099398500770594700250767971246637434262705741946800103755327277928822360410481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (16065774991405742578127436302376326176268181314294771824931420044831359949155860509912195635330755070543693163922995574978092637315989714181378805142693742003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (138605317987 : Int) * (50275769037203795551943989105372642172435456934572332750537991163005482391206363978968200037934962104228698164476881359210580035930481 : Int) * (16065774991405742578127436302376326176268181314294771824931420044831359949155860509912195635330755070543693163922995574978092637315989714181378805142693742003 : Int) = (6968488954442600915800532785963438718440782994650042434740692610472570837457487211842949946419000885281413346458361368303455217174858204430861747 : Int) * 1238116945763 * 12975975368389028366013202136659435628673212230058858368501297839571099398500770594700250767971246637434262705741946800103755327277928822360410481 := rfl
  have hBridge31 : (q11EdgeS004G038082P08LogY * q11EdgeS004G038082P08LogP6) = N3.frac (6968488954442600915800532785963438718440782994650042434740692610472570837457487211842949946419000885281413346458361368303455217174858204430861747) (16065774991405742578127436302376326176268181314294771824931420044831359949155860509912195635330755070543693163922995574978092637315989714181378805142693742003) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1238116945763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1238116945763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1532933571385499483652169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (138605317987 : Int) * (138605317987 : Int) * (1532933571385499483652169 : Int) = (19211434174277385732169 : Int) * 1238116945763 * 1238116945763 := rfl
  have hBridge36 : (q11EdgeS004G038082P08LogY * q11EdgeS004G038082P08LogY) = N3.frac (19211434174277385732169) (1532933571385499483652169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G038082P08LogY ^ 2) = (q11EdgeS004G038082P08LogY * q11EdgeS004G038082P08LogY) := pow_two q11EdgeS004G038082P08LogY
  have hBridge38 : (q11EdgeS004G038082P08LogY ^ 2) = N3.frac (19211434174277385732169) (1532933571385499483652169) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1532933571385499483652169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1532933571385499483652169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1532933571385499483652169 - (19211434174277385732169 : Int) * 1) * (1532933571385499483652169 : Int) = (1513722137211222097920000 : Int) * 1 * 1532933571385499483652169 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G038082P08LogY ^ 2)) = N3.frac (1513722137211222097920000) (1532933571385499483652169) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (16065774991405742578127436302376326176268181314294771824931420044831359949155860509912195635330755070543693163922995574978092637315989714181378805142693742003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1532933571385499483652169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (15864431251228416036852816431308987686686275197250573727657336963804733499929572976050613016973079132990603580245710895961544695098707563084842842235863040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1513722137211222097920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (6968488954442600915800532785963438718440782994650042434740692610472570837457487211842949946419000885281413346458361368303455217174858204430861747 : Int) * 1532933571385499483652169 * (15864431251228416036852816431308987686686275197250573727657336963804733499929572976050613016973079132990603580245710895961544695098707563084842842235863040000 : Int) = (6968488954442600915800532785963438718440782994650042434740692610472570837457487211842949946419000885281413346458361368303455217174858204430861747 : Int) * 16065774991405742578127436302376326176268181314294771824931420044831359949155860509912195635330755070543693163922995574978092637315989714181378805142693742003 * (1513722137211222097920000 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G038082P08LogY * q11EdgeS004G038082P08LogP6) / ((1 : Rat) - (q11EdgeS004G038082P08LogY ^ 2))) = N3.frac (6968488954442600915800532785963438718440782994650042434740692610472570837457487211842949946419000885281413346458361368303455217174858204430861747) (15864431251228416036852816431308987686686275197250573727657336963804733499929572976050613016973079132990603580245710895961544695098707563084842842235863040000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (15864431251228416036852816431308987686686275197250573727657336963804733499929572976050613016973079132990603580245710895961544695098707563084842842235863040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (7932215625614208018426408215654493843343137598625286863828668481902366749964786488025306508486539566495301790122855447980772347549353781542421421117931520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (6968488954442600915800532785963438718440782994650042434740692610472570837457487211842949946419000885281413346458361368303455217174858204430861747 : Int) * (7932215625614208018426408215654493843343137598625286863828668481902366749964786488025306508486539566495301790122855447980772347549353781542421421117931520000 : Int) = (6968488954442600915800532785963438718440782994650042434740692610472570837457487211842949946419000885281413346458361368303455217174858204430861747 : Int) * 1 * 15864431251228416036852816431308987686686275197250573727657336963804733499929572976050613016973079132990603580245710895961544695098707563084842842235863040000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G038082P08LogY * q11EdgeS004G038082P08LogP6) / ((1 : Rat) - (q11EdgeS004G038082P08LogY ^ 2)))) = N3.frac (6968488954442600915800532785963438718440782994650042434740692610472570837457487211842949946419000885281413346458361368303455217174858204430861747) (7932215625614208018426408215654493843343137598625286863828668481902366749964786488025306508486539566495301790122855447980772347549353781542421421117931520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS004G038082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS004G038082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS004G038082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G038082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1376722263751 : Int) * 549755813888 - (688361131875 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS004G038082P08LogUp - q11EdgeS004G038082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1376722263750 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (688361131875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1376722263750 : Int) = (1 : Int) * 1099511627776 * (688361131875 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G038082P08LogUp - q11EdgeS004G038082P08LogDown) / q11EdgeS004G038082P08LogDown) = N3.frac (1) (1376722263750) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (36314626663767955412144686723481155880098675525871794623258966637087151627431828274433223218367163437130387204954504701475695514200451955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (7932215625614208018426408215654493843343137598625286863828668481902366749964786488025306508486539566495301790122855447980772347549353781542421421117931520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1832341809516882052256500297816188077812264785282441265544422419319446719241865678733845803460390639860414713518379608483558412283900723536299348278242181120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((8164958736326153693994370129420036557656488870297184270859878141657040467440462398520475869860439899201391185019840968574480568102366408 : Int) * 7932215625614208018426408215654493843343137598625286863828668481902366749964786488025306508486539566495301790122855447980772347549353781542421421117931520000 - (6968488954442600915800532785963438718440782994650042434740692610472570837457487211842949946419000885281413346458361368303455217174858204430861747 : Int) * 36314626663767955412144686723481155880098675525871794623258966637087151627431828274433223218367163437130387204954504701475695514200451955) * (1832341809516882052256500297816188077812264785282441265544422419319446719241865678733845803460390639860414713518379608483558412283900723536299348278242181120000 : Int) = (411982626284825766130878569684600505995741981631182453043372626987859333370507725964136396870479245005305659831652901418074727037920391552953579821919626648443 : Int) * 36314626663767955412144686723481155880098675525871794623258966637087151627431828274433223218367163437130387204954504701475695514200451955 * 7932215625614208018426408215654493843343137598625286863828668481902366749964786488025306508486539566495301790122855447980772347549353781542421421117931520000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G038082P08LogY * q11EdgeS004G038082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G038082P08LogY * q11EdgeS004G038082P08LogP6) / ((1 : Rat) - (q11EdgeS004G038082P08LogY ^ 2))))) = N3.frac (411982626284825766130878569684600505995741981631182453043372626987859333370507725964136396870479245005305659831652901418074727037920391552953579821919626648443) (1832341809516882052256500297816188077812264785282441265544422419319446719241865678733845803460390639860414713518379608483558412283900723536299348278242181120000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G038082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1832341809516882052256500297816188077812264785282441265544422419319446719241865678733845803460390639860414713518379608483558412283900723536299348278242181120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1832341809516882052256500297816188077812264785282441265544422419319446719241865678733845803460390639860414713518379608483558412283900723536299348278242181120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((411982626284825766130878569684600505995741981631182453043372626987859333370507725964136396870479245005305659831652901418074727037920391552953579821919626648443 : Int) * 1 + (0 : Int) * 1832341809516882052256500297816188077812264785282441265544422419319446719241865678733845803460390639860414713518379608483558412283900723536299348278242181120000) * (1832341809516882052256500297816188077812264785282441265544422419319446719241865678733845803460390639860414713518379608483558412283900723536299348278242181120000 : Int) = (411982626284825766130878569684600505995741981631182453043372626987859333370507725964136396870479245005305659831652901418074727037920391552953579821919626648443 : Int) * 1832341809516882052256500297816188077812264785282441265544422419319446719241865678733845803460390639860414713518379608483558412283900723536299348278242181120000 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G038082P08LogY * q11EdgeS004G038082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G038082P08LogY * q11EdgeS004G038082P08LogP6) / ((1 : Rat) - (q11EdgeS004G038082P08LogY ^ 2))))) + ((q11EdgeS004G038082P08LogK : Rat) * L2.lo)) = N3.frac (411982626284825766130878569684600505995741981631182453043372626987859333370507725964136396870479245005305659831652901418074727037920391552953579821919626648443) (1832341809516882052256500297816188077812264785282441265544422419319446719241865678733845803460390639860414713518379608483558412283900723536299348278242181120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (36314626663767955412144686723481155880098675525871794623258966637087151627431828274433223218367163437130387204954504701475695514200451955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (7932215625614208018426408215654493843343137598625286863828668481902366749964786488025306508486539566495301790122855447980772347549353781542421421117931520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1832341809516882052256500297816188077812264785282441265544422419319446719241865678733845803460390639860414713518379608483558412283900723536299348278242181120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((8164958736326153693994370129420036557656488870297184270859878141657040467440462398520475869860439899201391185019840968574480568102366408 : Int) * 7932215625614208018426408215654493843343137598625286863828668481902366749964786488025306508486539566495301790122855447980772347549353781542421421117931520000 + (6968488954442600915800532785963438718440782994650042434740692610472570837457487211842949946419000885281413346458361368303455217174858204430861747 : Int) * 36314626663767955412144686723481155880098675525871794623258966637087151627431828274433223218367163437130387204954504701475695514200451955) * (1832341809516882052256500297816188077812264785282441265544422419319446719241865678733845803460390639860414713518379608483558412283900723536299348278242181120000 : Int) = (411982626288045208027831051307700352142857090319102094786900946592709533356546053691041755962350687880551238240652914384138489990076587863288364312366684775557 : Int) * 36314626663767955412144686723481155880098675525871794623258966637087151627431828274433223218367163437130387204954504701475695514200451955 * 7932215625614208018426408215654493843343137598625286863828668481902366749964786488025306508486539566495301790122855447980772347549353781542421421117931520000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G038082P08LogY * q11EdgeS004G038082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G038082P08LogY * q11EdgeS004G038082P08LogP6) / ((1 : Rat) - (q11EdgeS004G038082P08LogY ^ 2))))) = N3.frac (411982626288045208027831051307700352142857090319102094786900946592709533356546053691041755962350687880551238240652914384138489990076587863288364312366684775557) (1832341809516882052256500297816188077812264785282441265544422419319446719241865678733845803460390639860414713518379608483558412283900723536299348278242181120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1832341809516882052256500297816188077812264785282441265544422419319446719241865678733845803460390639860414713518379608483558412283900723536299348278242181120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1376722263750 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1832341809516882052256500297816188077812264785282441265544422419319446719241865678733845803460390639860414713518379608483558412283900723536299348278242181120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((411982626288045208027831051307700352142857090319102094786900946592709533356546053691041755962350687880551238240652914384138489990076587863288364312366684775557 : Int) * 1376722263750 + (1 : Int) * 1832341809516882052256500297816188077812264785282441265544422419319446719241865678733845803460390639860414713518379608483558412283900723536299348278242181120000) * (1832341809516882052256500297816188077812264785282441265544422419319446719241865678733845803460390639860414713518379608483558412283900723536299348278242181120000 : Int) = (411982626289376153170336292537592171924809235042535071073932711582966394392450432715610185862367147030705946153039149819940913003288034094092373654106582492293 : Int) * 1832341809516882052256500297816188077812264785282441265544422419319446719241865678733845803460390639860414713518379608483558412283900723536299348278242181120000 * 1376722263750 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G038082P08LogY * q11EdgeS004G038082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G038082P08LogY * q11EdgeS004G038082P08LogP6) / ((1 : Rat) - (q11EdgeS004G038082P08LogY ^ 2))))) + ((q11EdgeS004G038082P08LogUp - q11EdgeS004G038082P08LogDown) / q11EdgeS004G038082P08LogDown)) = N3.frac (411982626289376153170336292537592171924809235042535071073932711582966394392450432715610185862367147030705946153039149819940913003288034094092373654106582492293) (1832341809516882052256500297816188077812264785282441265544422419319446719241865678733845803460390639860414713518379608483558412283900723536299348278242181120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G038082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1832341809516882052256500297816188077812264785282441265544422419319446719241865678733845803460390639860414713518379608483558412283900723536299348278242181120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1832341809516882052256500297816188077812264785282441265544422419319446719241865678733845803460390639860414713518379608483558412283900723536299348278242181120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((411982626289376153170336292537592171924809235042535071073932711582966394392450432715610185862367147030705946153039149819940913003288034094092373654106582492293 : Int) * 1 + (0 : Int) * 1832341809516882052256500297816188077812264785282441265544422419319446719241865678733845803460390639860414713518379608483558412283900723536299348278242181120000) * (1832341809516882052256500297816188077812264785282441265544422419319446719241865678733845803460390639860414713518379608483558412283900723536299348278242181120000 : Int) = (411982626289376153170336292537592171924809235042535071073932711582966394392450432715610185862367147030705946153039149819940913003288034094092373654106582492293 : Int) * 1832341809516882052256500297816188077812264785282441265544422419319446719241865678733845803460390639860414713518379608483558412283900723536299348278242181120000 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G038082P08LogY * q11EdgeS004G038082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G038082P08LogY * q11EdgeS004G038082P08LogP6) / ((1 : Rat) - (q11EdgeS004G038082P08LogY ^ 2))))) + ((q11EdgeS004G038082P08LogUp - q11EdgeS004G038082P08LogDown) / q11EdgeS004G038082P08LogDown)) + ((q11EdgeS004G038082P08LogK : Rat) * L2.hi)) = N3.frac (411982626289376153170336292537592171924809235042535071073932711582966394392450432715610185862367147030705946153039149819940913003288034094092373654106582492293) (1832341809516882052256500297816188077812264785282441265544422419319446719241865678733845803460390639860414713518379608483558412283900723536299348278242181120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1832341809516882052256500297816188077812264785282441265544422419319446719241865678733845803460390639860414713518379608483558412283900723536299348278242181120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (247213530624 : Int) * 1832341809516882052256500297816188077812264785282441265544422419319446719241865678733845803460390639860414713518379608483558412283900723536299348278242181120000 ≤ (411982626284825766130878569684600505995741981631182453043372626987859333370507725964136396870479245005305659831652901418074727037920391552953579821919626648443 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1222965656600280933662417570465498528983732336219934437522272657885895253847613642099020298871555932210295638113304077831819294174574539350731786074075607072768 rfl
  have hInt114 : (411982626284825766130878569684600505995741981631182453043372626987859333370507725964136396870479245005305659831652901418074727037920391552953579821919626648443 : Int) * 1099511627776 < ((247213530624 : Int)+1) * 1832341809516882052256500297816188077812264785282441265544422419319446719241865678733845803460390639860414713518379608483558412283900723536299348278242181120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 609376152916601118594082727350689548828532449062506828022149761433551465394252036634825504588834707650119075405075530651739118109326184185567562204166574047231 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G038082P08LogY * q11EdgeS004G038082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G038082P08LogY * q11EdgeS004G038082P08LogP6) / ((1 : Rat) - (q11EdgeS004G038082P08LogY ^ 2))))) + ((q11EdgeS004G038082P08LogK : Rat) * L2.lo))) = N3.frac (247213530624) 1099511627776 := root129_rdn_cert (247213530624 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1832341809516882052256500297816188077812264785282441265544422419319446719241865678733845803460390639860414713518379608483558412283900723536299348278242181120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((247213530628 : Int)-1) * 1832341809516882052256500297816188077812264785282441265544422419319446719241865678733845803460390639860414713518379608483558412283900723536299348278242181120000 < (411982626289376153170336292537592171924809235042535071073932711582966394392450432715610185862367147030705946153039149819940913003288034094092373654106582492293 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 729143688814609171320058034047669447240743949072896567027431949155142650246387427366500103759860123832912558715933979295246670010092619910982543065098242490367 rfl
  have hInt118 : (411982626289376153170336292537592171924809235042535071073932711582966394392450432715610185862367147030705946153039149819940913003288034094092373654106582492293 : Int) * 1099511627776 ≤ (247213530628 : Int) * 1832341809516882052256500297816188077812264785282441265544422419319446719241865678733845803460390639860414713518379608483558412283900723536299348278242181120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1103198120702272880936442263768518630571520836209544698516990470164304068995478251367345699700530516027502154802445629188311742273808103625316805213143938629632 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G038082P08LogY * q11EdgeS004G038082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G038082P08LogY * q11EdgeS004G038082P08LogP6) / ((1 : Rat) - (q11EdgeS004G038082P08LogY ^ 2))))) + ((q11EdgeS004G038082P08LogUp - q11EdgeS004G038082P08LogDown) / q11EdgeS004G038082P08LogDown)) + ((q11EdgeS004G038082P08LogK : Rat) * L2.hi))) = N3.frac (247213530628) 1099511627776 := root129_rup_cert (247213530628 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G038082P08LogPositive.lo = N3.frac (482838927) (2147483648) := rfl
  have hBridge121 : q11EdgeS004G038082P08LogPositive.hi = N3.frac (61803382657) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (247213530624 : Int) * 2147483648 = (482838927 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G038082P08LogY * q11EdgeS004G038082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G038082P08LogY * q11EdgeS004G038082P08LogP6) / ((1 : Rat) - (q11EdgeS004G038082P08LogY ^ 2))))) + ((q11EdgeS004G038082P08LogK : Rat) * L2.lo))) = q11EdgeS004G038082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (247213530628 : Int) * 274877906944 = (61803382657 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G038082P08LogY * q11EdgeS004G038082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G038082P08LogY * q11EdgeS004G038082P08LogP6) / ((1 : Rat) - (q11EdgeS004G038082P08LogY ^ 2))))) + ((q11EdgeS004G038082P08LogUp - q11EdgeS004G038082P08LogDown) / q11EdgeS004G038082P08LogDown)) + ((q11EdgeS004G038082P08LogK : Rat) * L2.hi))) = q11EdgeS004G038082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G038082P08LogValue : QI := ⟨((482838927 : Rat) / 2147483648), ((61803382657 : Rat) / 274877906944)⟩
theorem q11EdgeS004G038082P08LogValue_exact : logI q11EdgeS004G038082P08LogArgument = q11EdgeS004G038082P08LogValue := by
  refine q11LogI082_exact q11EdgeS004G038082P08LogArgument q11EdgeS004G038082P08LogK q11EdgeS004G038082P08LogPositive q11EdgeS004G038082P08LogValue q11EdgeS004G038082P08LogK_exact q11EdgeS004G038082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082P08LogArgument = N3.frac (99856543370466899632064276461324776307361) (79749876526471513328433663506334025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (79749876526471513328433663506334025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79749876526471513328433663506334024999999 rfl
  have hInt7 : (0 : Int) * 79749876526471513328433663506334025000000 < (99856543370466899632064276461324776307361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99856543370466899632064276461324776307360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G038082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G038082P08LogPositive.lo = N3.frac (482838927) (2147483648) := rfl
  have hBridge10 : q11EdgeS004G038082P08LogPositive.hi = N3.frac (61803382657) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G038082P08LogValue.lo = N3.frac (482838927) (2147483648) := rfl
  have hBridge12 : q11EdgeS004G038082P08LogValue.hi = N3.frac (61803382657) (274877906944) := rfl
  have hInt13 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (482838927 : Int) * 2147483648 = (482838927 : Int) * 2147483648 := rfl
  have hBridge16 : q11EdgeS004G038082P08LogPositive.lo = q11EdgeS004G038082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (61803382657 : Int) * 274877906944 = (61803382657 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G038082P08LogPositive.hi = q11EdgeS004G038082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G038082P08AtanMagnitude : Rat := ((115903231118438717231 : Rat) / 293977863770000000000)
def q11EdgeS004G038082P08AtanReduced : Rat := ((115903231118438717231 : Rat) / 293977863770000000000)
def q11EdgeS004G038082P08AtanRatio : Rat := ((-62171401533122565538 : Rat) / 703858958658438717231)
def q11EdgeS004G038082P08AtanDown : Rat := ((-48559571531 : Rat) / 549755813888)
def q11EdgeS004G038082P08AtanUp : Rat := ((-97119143061 : Rat) / 1099511627776)
def q11EdgeS004G038082P08AtanIndex : Nat := 2
theorem q11EdgeS004G038082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G038082P08AtanArgument = q11EdgeS004G038082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS004G038082P08AtanArgument = N3.frac (115903231118438717231) (293977863770000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (293977863770000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293977863769999999999 rfl
  have hInt5 : (0 : Int) * 293977863770000000000 ≤ (115903231118438717231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 115903231118438717231 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G038082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G038082P08AtanMagnitude = N3.frac (115903231118438717231) (293977863770000000000) := rfl
  have hInt8 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (115903231118438717231 : Int) * 293977863770000000000 = (115903231118438717231 : Int) * 293977863770000000000 := rfl
  have hBridge11 : q11EdgeS004G038082P08AtanArgument = q11EdgeS004G038082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G038082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS004G038082P08AtanMagnitude = q11EdgeS004G038082P08AtanReduced := by
  have hBridge1 : q11EdgeS004G038082P08AtanMagnitude = N3.frac (115903231118438717231) (293977863770000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (293977863770000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293977863769999999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (115903231118438717231 : Int) * 1 ≤ (1 : Int) * 293977863770000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 178074632651561282769 rfl
  have hBridge6 : q11EdgeS004G038082P08AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G038082P08AtanReduced = N3.frac (115903231118438717231) (293977863770000000000) := rfl
  have hInt8 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (115903231118438717231 : Int) * 293977863770000000000 = (115903231118438717231 : Int) * 293977863770000000000 := rfl
  have hBridge11 : q11EdgeS004G038082P08AtanMagnitude = q11EdgeS004G038082P08AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G038082P08AtanIndex_exact : atIdx q11EdgeS004G038082P08AtanReduced = q11EdgeS004G038082P08AtanIndex := by
  have hBridge1 : q11EdgeS004G038082P08AtanReduced = N3.frac (115903231118438717231) (293977863770000000000) := rfl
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
  have hInt12 : (1 : Int) * 293977863770000000000 ≤ (115903231118438717231 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 633247985177509737848 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G038082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (293977863770000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293977863769999999999 rfl
  have hInt24 : (3 : Int) * 293977863770000000000 ≤ (115903231118438717231 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45292257637509737848 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G038082P08AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (293977863770000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293977863769999999999 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (115903231118438717231 : Int) * 8 < (5 : Int) * 293977863770000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 542663469902490262151 rfl
  have hBridge37 : q11EdgeS004G038082P08AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G038082P08AtanIndex]
theorem q11EdgeS004G038082P08AtanRatio_exact : (q11EdgeS004G038082P08AtanReduced - (q11EdgeS004G038082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS004G038082P08AtanReduced * ((q11EdgeS004G038082P08AtanIndex : Rat) / 4)) = q11EdgeS004G038082P08AtanRatio := by
  have hBridge1 : q11EdgeS004G038082P08AtanReduced = N3.frac (115903231118438717231) (293977863770000000000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G038082P08AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G038082P08AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G038082P08AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G038082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((115903231118438717231 : Int) * 2 - (1 : Int) * 293977863770000000000) * (293977863770000000000 : Int) = (-31085700766561282769 : Int) * 293977863770000000000 * 2 := rfl
  have hBridge16 : (q11EdgeS004G038082P08AtanReduced - ((q11EdgeS004G038082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-31085700766561282769) (293977863770000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (587955727540000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (115903231118438717231 : Int) * (1 : Int) * (587955727540000000000 : Int) = (115903231118438717231 : Int) * 293977863770000000000 * 2 := rfl
  have hBridge22 : (q11EdgeS004G038082P08AtanReduced * ((q11EdgeS004G038082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (115903231118438717231) (587955727540000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (587955727540000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (587955727540000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 587955727540000000000 + (115903231118438717231 : Int) * 1) * (587955727540000000000 : Int) = (703858958658438717231 : Int) * 1 * 587955727540000000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G038082P08AtanReduced * ((q11EdgeS004G038082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (703858958658438717231) (587955727540000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (587955727540000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (703858958658438717231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (703858958658438717231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-31085700766561282769 : Int) * 587955727540000000000 * (703858958658438717231 : Int) = (-62171401533122565538 : Int) * 293977863770000000000 * (703858958658438717231 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G038082P08AtanReduced - ((q11EdgeS004G038082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G038082P08AtanReduced * ((q11EdgeS004G038082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-62171401533122565538) (703858958658438717231) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G038082P08AtanRatio = N3.frac (-62171401533122565538) (703858958658438717231) := rfl
  have hInt35 : (703858958658438717231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (703858958658438717231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-62171401533122565538 : Int) * 703858958658438717231 = (-62171401533122565538 : Int) * 703858958658438717231 := rfl
  have hBridge38 : ((q11EdgeS004G038082P08AtanReduced - ((q11EdgeS004G038082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G038082P08AtanReduced * ((q11EdgeS004G038082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G038082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G038082P08AtanDown_exact : rdn q11EdgeS004G038082P08AtanRatio = q11EdgeS004G038082P08AtanDown := by
  have hBridge1 : q11EdgeS004G038082P08AtanRatio = N3.frac (-62171401533122565538) (703858958658438717231) := rfl
  have hInt2 : 0 < (703858958658438717231 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-97119143062 : Int) * 703858958658438717231 ≤ (-62171401533122565538 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 620359357513632317834 rfl
  have hInt4 : (-62171401533122565538 : Int) * 1099511627776 < ((-97119143062 : Int)+1) * 703858958658438717231 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 83499601144806399396 rfl
  have hBridge5 : (rdn q11EdgeS004G038082P08AtanRatio) = N3.frac (-97119143062) 1099511627776 := root129_rdn_cert (-97119143062 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G038082P08AtanDown = N3.frac (-48559571531) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-97119143062 : Int) * 549755813888 = (-48559571531 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G038082P08AtanRatio) = q11EdgeS004G038082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G038082P08AtanUp_exact : rup q11EdgeS004G038082P08AtanRatio = q11EdgeS004G038082P08AtanUp := by
  have hBridge1 : q11EdgeS004G038082P08AtanRatio = N3.frac (-62171401533122565538) (703858958658438717231) := rfl
  have hInt2 : 0 < (703858958658438717231 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-97119143061 : Int)-1) * 703858958658438717231 < (-62171401533122565538 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 620359357513632317833 rfl
  have hInt4 : (-62171401533122565538 : Int) * 1099511627776 ≤ (-97119143061 : Int) * 703858958658438717231 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83499601144806399397 rfl
  have hBridge5 : (rup q11EdgeS004G038082P08AtanRatio) = N3.frac (-97119143061) 1099511627776 := root129_rup_cert (-97119143061 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G038082P08AtanUp = N3.frac (-97119143061) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-97119143061 : Int) * 1099511627776 = (-97119143061 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G038082P08AtanRatio) = q11EdgeS004G038082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G038082P08AtanH0 : Rat := ((8715170392771281206235492442509969289180809923641560356798583226989413557824060324728817775630463838007021085050753383037 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS004G038082P08AtanH1 : Rat := ((9592109633467552145580914119501510622406833795509951633812383666542165065023143351618569743114843 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS004G038082P08AtanH2 : Rat := ((19025664832307697707287849225874605191320002547924292020128489841415496717 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G038082P08AtanH3 : Rat := ((8988515980077509132003672636869273189326730799119 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G038082P08AtanH4 : Rat := ((3303323716054761479286335 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G038082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G038082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G038082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G038082P08AtanP1 : Rat := ((2358031987274305683961 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G038082P08AtanP2 : Rat := ((5560314853008811323067145329267312012649521 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G038082P08AtanP3 : Rat := ((13111400282711206261433208803923503635209375710858045341684032681 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G038082P08AtanP4 : Rat := ((30917101264590399070049737020683414790013650773483711777794030210581555675114381529441 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G038082P08AtanP5 : Rat := ((72903513735703048068747301023133504138987823188145641463474005776096436862837362019177511761607818762995801 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G038082P08AtanP6 : Rat := ((171908817373479499477936893618156818286753571817407421031380023531977476272853028958275135896715406554880825411515479150676047761 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G038082P08AtanH6_exact : hsum (-q11EdgeS004G038082P08AtanDown ^ 2) 6 0 = q11EdgeS004G038082P08AtanH6 := by
  have hBridge1 : q11EdgeS004G038082P08AtanDown = N3.frac (-48559571531) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-48559571531 : Int) * (-48559571531 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2358031987274305683961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G038082P08AtanDown * q11EdgeS004G038082P08AtanDown) = N3.frac (2358031987274305683961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P08AtanDown ^ 2) = (q11EdgeS004G038082P08AtanDown * q11EdgeS004G038082P08AtanDown) := pow_two q11EdgeS004G038082P08AtanDown
  have hBridge8 : (q11EdgeS004G038082P08AtanDown ^ 2) = N3.frac (2358031987274305683961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082P08AtanDown ^ 2)) = N3.frac (-2358031987274305683961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2358031987274305683961) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G038082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G038082P08AtanH5_exact : hsum (-q11EdgeS004G038082P08AtanDown ^ 2) 5 1 = q11EdgeS004G038082P08AtanH5 := by
  have hBridge1 : q11EdgeS004G038082P08AtanDown = N3.frac (-48559571531) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-48559571531 : Int) * (-48559571531 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2358031987274305683961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G038082P08AtanDown * q11EdgeS004G038082P08AtanDown) = N3.frac (2358031987274305683961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P08AtanDown ^ 2) = (q11EdgeS004G038082P08AtanDown * q11EdgeS004G038082P08AtanDown) := pow_two q11EdgeS004G038082P08AtanDown
  have hBridge8 : (q11EdgeS004G038082P08AtanDown ^ 2) = N3.frac (2358031987274305683961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082P08AtanDown ^ 2)) = N3.frac (-2358031987274305683961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2358031987274305683961) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2358031987274305683961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G038082P08AtanDown ^ 2)) * q11EdgeS004G038082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G038082P08AtanDown ^ 2)) * q11EdgeS004G038082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G038082P08AtanDown ^ 2)) * q11EdgeS004G038082P08AtanH6)) = q11EdgeS004G038082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082P08AtanDown ^ 2) 5 0 q11EdgeS004G038082P08AtanH6 q11EdgeS004G038082P08AtanH5 q11EdgeS004G038082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_425b6cc19e3259f7 : q11EdgeS004G038082P08AtanH4 = N3.frac (3303323716054761479286335) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G038082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P08AtanH4_exact : hsum (-q11EdgeS004G038082P08AtanDown ^ 2) 4 2 = q11EdgeS004G038082P08AtanH4 := by
  have hBridge1 : q11EdgeS004G038082P08AtanDown = N3.frac (-48559571531) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-48559571531 : Int) * (-48559571531 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2358031987274305683961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G038082P08AtanDown * q11EdgeS004G038082P08AtanDown) = N3.frac (2358031987274305683961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P08AtanDown ^ 2) = (q11EdgeS004G038082P08AtanDown * q11EdgeS004G038082P08AtanDown) := pow_two q11EdgeS004G038082P08AtanDown
  have hBridge8 : (q11EdgeS004G038082P08AtanDown ^ 2) = N3.frac (2358031987274305683961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082P08AtanDown ^ 2)) = N3.frac (-2358031987274305683961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2358031987274305683961) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082P08AtanH4 = N3.frac (3303323716054761479286335) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_425b6cc19e3259f7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2358031987274305683961 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2358031987274305683961 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G038082P08AtanDown ^ 2)) * q11EdgeS004G038082P08AtanH5) = N3.frac (-2358031987274305683961) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2358031987274305683961 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3303323716054761479286335 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G038082P08AtanDown ^ 2)) * q11EdgeS004G038082P08AtanH5)) = N3.frac (3303323716054761479286335) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3303323716054761479286335 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3303323716054761479286335 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G038082P08AtanDown ^ 2)) * q11EdgeS004G038082P08AtanH5)) = q11EdgeS004G038082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082P08AtanDown ^ 2) 4 1 q11EdgeS004G038082P08AtanH5 q11EdgeS004G038082P08AtanH4 q11EdgeS004G038082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_05293ab39785593f : q11EdgeS004G038082P08AtanH3 = N3.frac (8988515980077509132003672636869273189326730799119) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G038082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P08AtanH3_exact : hsum (-q11EdgeS004G038082P08AtanDown ^ 2) 3 3 = q11EdgeS004G038082P08AtanH3 := by
  have hBridge1 : q11EdgeS004G038082P08AtanDown = N3.frac (-48559571531) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-48559571531 : Int) * (-48559571531 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2358031987274305683961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G038082P08AtanDown * q11EdgeS004G038082P08AtanDown) = N3.frac (2358031987274305683961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P08AtanDown ^ 2) = (q11EdgeS004G038082P08AtanDown * q11EdgeS004G038082P08AtanDown) := pow_two q11EdgeS004G038082P08AtanDown
  have hBridge8 : (q11EdgeS004G038082P08AtanDown ^ 2) = N3.frac (2358031987274305683961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082P08AtanDown ^ 2)) = N3.frac (-2358031987274305683961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2358031987274305683961) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082P08AtanH3 = N3.frac (8988515980077509132003672636869273189326730799119) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_05293ab39785593f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082P08AtanH4 = N3.frac (3303323716054761479286335) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_425b6cc19e3259f7
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2358031987274305683961 : Int) * (3303323716054761479286335 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-7789342986778953483089609366103999256335972935 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G038082P08AtanDown ^ 2)) * q11EdgeS004G038082P08AtanH4) = N3.frac (-7789342986778953483089609366103999256335972935) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-7789342986778953483089609366103999256335972935 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8988515980077509132003672636869273189326730799119 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G038082P08AtanDown ^ 2)) * q11EdgeS004G038082P08AtanH4)) = N3.frac (8988515980077509132003672636869273189326730799119) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8988515980077509132003672636869273189326730799119 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8988515980077509132003672636869273189326730799119 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G038082P08AtanDown ^ 2)) * q11EdgeS004G038082P08AtanH4)) = q11EdgeS004G038082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082P08AtanDown ^ 2) 3 2 q11EdgeS004G038082P08AtanH4 q11EdgeS004G038082P08AtanH3 q11EdgeS004G038082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_cfc99d0514019374 : q11EdgeS004G038082P08AtanH2 = N3.frac (19025664832307697707287849225874605191320002547924292020128489841415496717) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G038082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P08AtanH2_exact : hsum (-q11EdgeS004G038082P08AtanDown ^ 2) 2 4 = q11EdgeS004G038082P08AtanH2 := by
  have hBridge1 : q11EdgeS004G038082P08AtanDown = N3.frac (-48559571531) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-48559571531 : Int) * (-48559571531 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2358031987274305683961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G038082P08AtanDown * q11EdgeS004G038082P08AtanDown) = N3.frac (2358031987274305683961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P08AtanDown ^ 2) = (q11EdgeS004G038082P08AtanDown * q11EdgeS004G038082P08AtanDown) := pow_two q11EdgeS004G038082P08AtanDown
  have hBridge8 : (q11EdgeS004G038082P08AtanDown ^ 2) = N3.frac (2358031987274305683961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082P08AtanDown ^ 2)) = N3.frac (-2358031987274305683961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2358031987274305683961) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082P08AtanH2 = N3.frac (19025664832307697707287849225874605191320002547924292020128489841415496717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_cfc99d0514019374
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082P08AtanH3 = N3.frac (8988515980077509132003672636869273189326730799119) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_05293ab39785593f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2358031987274305683961 : Int) * (8988515980077509132003672636869273189326730799119 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-21195208199149022296258804871461872574894304586403902156405461391230359 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G038082P08AtanDown ^ 2)) * q11EdgeS004G038082P08AtanH3) = N3.frac (-21195208199149022296258804871461872574894304586403902156405461391230359) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-21195208199149022296258804871461872574894304586403902156405461391230359 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19025664832307697707287849225874605191320002547924292020128489841415496717 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G038082P08AtanDown ^ 2)) * q11EdgeS004G038082P08AtanH3)) = N3.frac (19025664832307697707287849225874605191320002547924292020128489841415496717) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19025664832307697707287849225874605191320002547924292020128489841415496717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19025664832307697707287849225874605191320002547924292020128489841415496717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G038082P08AtanDown ^ 2)) * q11EdgeS004G038082P08AtanH3)) = q11EdgeS004G038082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082P08AtanDown ^ 2) 2 3 q11EdgeS004G038082P08AtanH3 q11EdgeS004G038082P08AtanH2 q11EdgeS004G038082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5327c6a914b7dfb5 : q11EdgeS004G038082P08AtanH1 = N3.frac (9592109633467552145580914119501510622406833795509951633812383666542165065023143351618569743114843) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G038082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P08AtanH1_exact : hsum (-q11EdgeS004G038082P08AtanDown ^ 2) 1 5 = q11EdgeS004G038082P08AtanH1 := by
  have hBridge1 : q11EdgeS004G038082P08AtanDown = N3.frac (-48559571531) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-48559571531 : Int) * (-48559571531 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2358031987274305683961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G038082P08AtanDown * q11EdgeS004G038082P08AtanDown) = N3.frac (2358031987274305683961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P08AtanDown ^ 2) = (q11EdgeS004G038082P08AtanDown * q11EdgeS004G038082P08AtanDown) := pow_two q11EdgeS004G038082P08AtanDown
  have hBridge8 : (q11EdgeS004G038082P08AtanDown ^ 2) = N3.frac (2358031987274305683961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082P08AtanDown ^ 2)) = N3.frac (-2358031987274305683961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2358031987274305683961) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082P08AtanH1 = N3.frac (9592109633467552145580914119501510622406833795509951633812383666542165065023143351618569743114843) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5327c6a914b7dfb5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082P08AtanH2 = N3.frac (19025664832307697707287849225874605191320002547924292020128489841415496717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_cfc99d0514019374
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2358031987274305683961 : Int) * (19025664832307697707287849225874605191320002547924292020128489841415496717 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-44863126253741390224750218880648332148336998716352855597120462499490338401231004930341235056037 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G038082P08AtanDown ^ 2)) * q11EdgeS004G038082P08AtanH2) = N3.frac (-44863126253741390224750218880648332148336998716352855597120462499490338401231004930341235056037) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-44863126253741390224750218880648332148336998716352855597120462499490338401231004930341235056037 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9592109633467552145580914119501510622406833795509951633812383666542165065023143351618569743114843 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G038082P08AtanDown ^ 2)) * q11EdgeS004G038082P08AtanH2)) = N3.frac (9592109633467552145580914119501510622406833795509951633812383666542165065023143351618569743114843) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9592109633467552145580914119501510622406833795509951633812383666542165065023143351618569743114843 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9592109633467552145580914119501510622406833795509951633812383666542165065023143351618569743114843 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G038082P08AtanDown ^ 2)) * q11EdgeS004G038082P08AtanH2)) = q11EdgeS004G038082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082P08AtanDown ^ 2) 1 4 q11EdgeS004G038082P08AtanH2 q11EdgeS004G038082P08AtanH1 q11EdgeS004G038082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_cb42096194d1da3c : q11EdgeS004G038082P08AtanH0 = N3.frac (8715170392771281206235492442509969289180809923641560356798583226989413557824060324728817775630463838007021085050753383037) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G038082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P08AtanH0_exact : hsum (-q11EdgeS004G038082P08AtanDown ^ 2) 0 6 = q11EdgeS004G038082P08AtanH0 := by
  have hBridge1 : q11EdgeS004G038082P08AtanDown = N3.frac (-48559571531) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-48559571531 : Int) * (-48559571531 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2358031987274305683961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G038082P08AtanDown * q11EdgeS004G038082P08AtanDown) = N3.frac (2358031987274305683961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P08AtanDown ^ 2) = (q11EdgeS004G038082P08AtanDown * q11EdgeS004G038082P08AtanDown) := pow_two q11EdgeS004G038082P08AtanDown
  have hBridge8 : (q11EdgeS004G038082P08AtanDown ^ 2) = N3.frac (2358031987274305683961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082P08AtanDown ^ 2)) = N3.frac (-2358031987274305683961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2358031987274305683961) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082P08AtanH0 = N3.frac (8715170392771281206235492442509969289180809923641560356798583226989413557824060324728817775630463838007021085050753383037) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_cb42096194d1da3c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082P08AtanH1 = N3.frac (9592109633467552145580914119501510622406833795509951633812383666542165065023143351618569743114843) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5327c6a914b7dfb5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2358031987274305683961 : Int) * (9592109633467552145580914119501510622406833795509951633812383666542165065023143351618569743114843 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-22618501341158503879507490097878508233673056976857096285630318336117702223161100458409909052815054498256738079686133123 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G038082P08AtanDown ^ 2)) * q11EdgeS004G038082P08AtanH1) = N3.frac (-22618501341158503879507490097878508233673056976857096285630318336117702223161100458409909052815054498256738079686133123) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-22618501341158503879507490097878508233673056976857096285630318336117702223161100458409909052815054498256738079686133123 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8715170392771281206235492442509969289180809923641560356798583226989413557824060324728817775630463838007021085050753383037 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G038082P08AtanDown ^ 2)) * q11EdgeS004G038082P08AtanH1)) = N3.frac (8715170392771281206235492442509969289180809923641560356798583226989413557824060324728817775630463838007021085050753383037) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8715170392771281206235492442509969289180809923641560356798583226989413557824060324728817775630463838007021085050753383037 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8715170392771281206235492442509969289180809923641560356798583226989413557824060324728817775630463838007021085050753383037 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G038082P08AtanDown ^ 2)) * q11EdgeS004G038082P08AtanH1)) = q11EdgeS004G038082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082P08AtanDown ^ 2) 0 5 q11EdgeS004G038082P08AtanH1 q11EdgeS004G038082P08AtanH0 q11EdgeS004G038082P08AtanH1_exact hBridge33
theorem q11EdgeS004G038082P08AtanP0_exact : (q11EdgeS004G038082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G038082P08AtanP0 := by
  have hBridge1 : q11EdgeS004G038082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G038082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c59a91a9da228fbe : q11EdgeS004G038082P08AtanP1 = N3.frac (2358031987274305683961) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G038082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P08AtanP1_exact : (q11EdgeS004G038082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G038082P08AtanP1 := by
  have hBridge1 : q11EdgeS004G038082P08AtanP1 = N3.frac (2358031987274305683961) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c59a91a9da228fbe
  have hBridge2 : q11EdgeS004G038082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G038082P08AtanDown = N3.frac (-48559571531) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-48559571531 : Int) * (-48559571531 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2358031987274305683961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G038082P08AtanDown * q11EdgeS004G038082P08AtanDown) = N3.frac (2358031987274305683961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P08AtanDown ^ 2) = (q11EdgeS004G038082P08AtanDown * q11EdgeS004G038082P08AtanDown) := pow_two q11EdgeS004G038082P08AtanDown
  have hBridge10 : (q11EdgeS004G038082P08AtanDown ^ 2) = N3.frac (2358031987274305683961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2358031987274305683961 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2358031987274305683961 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082P08AtanP0 * (q11EdgeS004G038082P08AtanDown ^ 2)) = N3.frac (2358031987274305683961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2358031987274305683961 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2358031987274305683961 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082P08AtanP0 * (q11EdgeS004G038082P08AtanDown ^ 2)) = q11EdgeS004G038082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P08AtanDown ^ 2) 0 q11EdgeS004G038082P08AtanP0 q11EdgeS004G038082P08AtanP1 q11EdgeS004G038082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_809174b5a0e2cee4 : q11EdgeS004G038082P08AtanP2 = N3.frac (5560314853008811323067145329267312012649521) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G038082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P08AtanP2_exact : (q11EdgeS004G038082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G038082P08AtanP2 := by
  have hBridge1 : q11EdgeS004G038082P08AtanP2 = N3.frac (5560314853008811323067145329267312012649521) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_809174b5a0e2cee4
  have hBridge2 : q11EdgeS004G038082P08AtanP1 = N3.frac (2358031987274305683961) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c59a91a9da228fbe
  have hBridge3 : q11EdgeS004G038082P08AtanDown = N3.frac (-48559571531) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-48559571531 : Int) * (-48559571531 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2358031987274305683961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G038082P08AtanDown * q11EdgeS004G038082P08AtanDown) = N3.frac (2358031987274305683961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P08AtanDown ^ 2) = (q11EdgeS004G038082P08AtanDown * q11EdgeS004G038082P08AtanDown) := pow_two q11EdgeS004G038082P08AtanDown
  have hBridge10 : (q11EdgeS004G038082P08AtanDown ^ 2) = N3.frac (2358031987274305683961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2358031987274305683961 : Int) * (2358031987274305683961 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (5560314853008811323067145329267312012649521 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082P08AtanP1 * (q11EdgeS004G038082P08AtanDown ^ 2)) = N3.frac (5560314853008811323067145329267312012649521) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5560314853008811323067145329267312012649521 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (5560314853008811323067145329267312012649521 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082P08AtanP1 * (q11EdgeS004G038082P08AtanDown ^ 2)) = q11EdgeS004G038082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P08AtanDown ^ 2) 1 q11EdgeS004G038082P08AtanP1 q11EdgeS004G038082P08AtanP2 q11EdgeS004G038082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6e63ce5206da02a7 : q11EdgeS004G038082P08AtanP3 = N3.frac (13111400282711206261433208803923503635209375710858045341684032681) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G038082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P08AtanP3_exact : (q11EdgeS004G038082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G038082P08AtanP3 := by
  have hBridge1 : q11EdgeS004G038082P08AtanP3 = N3.frac (13111400282711206261433208803923503635209375710858045341684032681) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6e63ce5206da02a7
  have hBridge2 : q11EdgeS004G038082P08AtanP2 = N3.frac (5560314853008811323067145329267312012649521) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_809174b5a0e2cee4
  have hBridge3 : q11EdgeS004G038082P08AtanDown = N3.frac (-48559571531) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-48559571531 : Int) * (-48559571531 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2358031987274305683961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G038082P08AtanDown * q11EdgeS004G038082P08AtanDown) = N3.frac (2358031987274305683961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P08AtanDown ^ 2) = (q11EdgeS004G038082P08AtanDown * q11EdgeS004G038082P08AtanDown) := pow_two q11EdgeS004G038082P08AtanDown
  have hBridge10 : (q11EdgeS004G038082P08AtanDown ^ 2) = N3.frac (2358031987274305683961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5560314853008811323067145329267312012649521 : Int) * (2358031987274305683961 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (13111400282711206261433208803923503635209375710858045341684032681 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082P08AtanP2 * (q11EdgeS004G038082P08AtanDown ^ 2)) = N3.frac (13111400282711206261433208803923503635209375710858045341684032681) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13111400282711206261433208803923503635209375710858045341684032681 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (13111400282711206261433208803923503635209375710858045341684032681 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082P08AtanP2 * (q11EdgeS004G038082P08AtanDown ^ 2)) = q11EdgeS004G038082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P08AtanDown ^ 2) 2 q11EdgeS004G038082P08AtanP2 q11EdgeS004G038082P08AtanP3 q11EdgeS004G038082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6d0c4059ae3ac232 : q11EdgeS004G038082P08AtanP4 = N3.frac (30917101264590399070049737020683414790013650773483711777794030210581555675114381529441) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G038082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P08AtanP4_exact : (q11EdgeS004G038082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G038082P08AtanP4 := by
  have hBridge1 : q11EdgeS004G038082P08AtanP4 = N3.frac (30917101264590399070049737020683414790013650773483711777794030210581555675114381529441) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6d0c4059ae3ac232
  have hBridge2 : q11EdgeS004G038082P08AtanP3 = N3.frac (13111400282711206261433208803923503635209375710858045341684032681) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6e63ce5206da02a7
  have hBridge3 : q11EdgeS004G038082P08AtanDown = N3.frac (-48559571531) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-48559571531 : Int) * (-48559571531 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2358031987274305683961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G038082P08AtanDown * q11EdgeS004G038082P08AtanDown) = N3.frac (2358031987274305683961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P08AtanDown ^ 2) = (q11EdgeS004G038082P08AtanDown * q11EdgeS004G038082P08AtanDown) := pow_two q11EdgeS004G038082P08AtanDown
  have hBridge10 : (q11EdgeS004G038082P08AtanDown ^ 2) = N3.frac (2358031987274305683961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13111400282711206261433208803923503635209375710858045341684032681 : Int) * (2358031987274305683961 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (30917101264590399070049737020683414790013650773483711777794030210581555675114381529441 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082P08AtanP3 * (q11EdgeS004G038082P08AtanDown ^ 2)) = N3.frac (30917101264590399070049737020683414790013650773483711777794030210581555675114381529441) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30917101264590399070049737020683414790013650773483711777794030210581555675114381529441 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (30917101264590399070049737020683414790013650773483711777794030210581555675114381529441 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082P08AtanP3 * (q11EdgeS004G038082P08AtanDown ^ 2)) = q11EdgeS004G038082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P08AtanDown ^ 2) 3 q11EdgeS004G038082P08AtanP3 q11EdgeS004G038082P08AtanP4 q11EdgeS004G038082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8ec5ba32ed94ba16 : q11EdgeS004G038082P08AtanP5 = N3.frac (72903513735703048068747301023133504138987823188145641463474005776096436862837362019177511761607818762995801) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G038082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P08AtanP5_exact : (q11EdgeS004G038082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G038082P08AtanP5 := by
  have hBridge1 : q11EdgeS004G038082P08AtanP5 = N3.frac (72903513735703048068747301023133504138987823188145641463474005776096436862837362019177511761607818762995801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8ec5ba32ed94ba16
  have hBridge2 : q11EdgeS004G038082P08AtanP4 = N3.frac (30917101264590399070049737020683414790013650773483711777794030210581555675114381529441) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6d0c4059ae3ac232
  have hBridge3 : q11EdgeS004G038082P08AtanDown = N3.frac (-48559571531) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-48559571531 : Int) * (-48559571531 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2358031987274305683961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G038082P08AtanDown * q11EdgeS004G038082P08AtanDown) = N3.frac (2358031987274305683961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P08AtanDown ^ 2) = (q11EdgeS004G038082P08AtanDown * q11EdgeS004G038082P08AtanDown) := pow_two q11EdgeS004G038082P08AtanDown
  have hBridge10 : (q11EdgeS004G038082P08AtanDown ^ 2) = N3.frac (2358031987274305683961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (30917101264590399070049737020683414790013650773483711777794030210581555675114381529441 : Int) * (2358031987274305683961 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (72903513735703048068747301023133504138987823188145641463474005776096436862837362019177511761607818762995801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082P08AtanP4 * (q11EdgeS004G038082P08AtanDown ^ 2)) = N3.frac (72903513735703048068747301023133504138987823188145641463474005776096436862837362019177511761607818762995801) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (72903513735703048068747301023133504138987823188145641463474005776096436862837362019177511761607818762995801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (72903513735703048068747301023133504138987823188145641463474005776096436862837362019177511761607818762995801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082P08AtanP4 * (q11EdgeS004G038082P08AtanDown ^ 2)) = q11EdgeS004G038082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P08AtanDown ^ 2) 4 q11EdgeS004G038082P08AtanP4 q11EdgeS004G038082P08AtanP5 q11EdgeS004G038082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_361f36867bab1d3c : q11EdgeS004G038082P08AtanP6 = N3.frac (171908817373479499477936893618156818286753571817407421031380023531977476272853028958275135896715406554880825411515479150676047761) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G038082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P08AtanP6_exact : (q11EdgeS004G038082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G038082P08AtanP6 := by
  have hBridge1 : q11EdgeS004G038082P08AtanP6 = N3.frac (171908817373479499477936893618156818286753571817407421031380023531977476272853028958275135896715406554880825411515479150676047761) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_361f36867bab1d3c
  have hBridge2 : q11EdgeS004G038082P08AtanP5 = N3.frac (72903513735703048068747301023133504138987823188145641463474005776096436862837362019177511761607818762995801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8ec5ba32ed94ba16
  have hBridge3 : q11EdgeS004G038082P08AtanDown = N3.frac (-48559571531) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-48559571531 : Int) * (-48559571531 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2358031987274305683961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G038082P08AtanDown * q11EdgeS004G038082P08AtanDown) = N3.frac (2358031987274305683961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P08AtanDown ^ 2) = (q11EdgeS004G038082P08AtanDown * q11EdgeS004G038082P08AtanDown) := pow_two q11EdgeS004G038082P08AtanDown
  have hBridge10 : (q11EdgeS004G038082P08AtanDown ^ 2) = N3.frac (2358031987274305683961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (72903513735703048068747301023133504138987823188145641463474005776096436862837362019177511761607818762995801 : Int) * (2358031987274305683961 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (171908817373479499477936893618156818286753571817407421031380023531977476272853028958275135896715406554880825411515479150676047761 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082P08AtanP5 * (q11EdgeS004G038082P08AtanDown ^ 2)) = N3.frac (171908817373479499477936893618156818286753571817407421031380023531977476272853028958275135896715406554880825411515479150676047761) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (171908817373479499477936893618156818286753571817407421031380023531977476272853028958275135896715406554880825411515479150676047761 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (171908817373479499477936893618156818286753571817407421031380023531977476272853028958275135896715406554880825411515479150676047761 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082P08AtanP5 * (q11EdgeS004G038082P08AtanDown ^ 2)) = q11EdgeS004G038082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P08AtanDown ^ 2) 5 q11EdgeS004G038082P08AtanP5 q11EdgeS004G038082P08AtanP6 q11EdgeS004G038082P08AtanP5_exact hBridge19
def q11EdgeS004G038082P08AtanSeries : QI := ⟨((-1662775981965969452815189238639789715526792710915077151193661822475496188553158410511570743949670597543020423383594181051596629852259563519564266178457874899 : Rat) / (45045 * 2 ^ 507)), ((-1662775981948746177207180784157240667916185039154507701746086084115059376079392859679156062846686862063940410124155019093788157290878408461018553445989502509 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS004G038082P08AtanShifted : QI := ⟨((675956383290218279251851187505403441802330086787092329382228126889194845846390225086093951144267798986606534404212776792177878572380567981256234709366708558877445302162589 : Rat) / (4295825958251953125 * 2 ^ 507)), ((135191276658372163762565100612842397698826897644339969850129180301923252496654920567888053029088200907563078133035399121995732898490557486127952440026463212817877203804743 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS004G038082P08AtanPositive : QI := ⟨((675956383290218279251851187505403441802330086787092329382228126889194845846390225086093951144267798986606534404212776792177878572380567981256234709366708558877445302162589 : Rat) / (4295825958251953125 * 2 ^ 507)), ((135191276658372163762565100612842397698826897644339969850129180301923252496654920567888053029088200907563078133035399121995732898490557486127952440026463212817877203804743 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS004G038082P08AtanValue : QI := ⟨((412918195293 : Rat) / 1099511627776), ((412918195295 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_63644d1bf11d749e : q11EdgeS004G038082P08AtanSeries.lo = N3.frac (-1662775981965969452815189238639789715526792710915077151193661822475496188553158410511570743949670597543020423383594181051596629852259563519564266178457874899) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G038082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b434b945fd8a116b : q11EdgeS004G038082P08AtanSeries.hi = N3.frac (-1662775981948746177207180784157240667916185039154507701746086084115059376079392859679156062846686862063940410124155019093788157290878408461018553445989502509) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G038082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P08AtanSeries_exact : atser q11EdgeS004G038082P08AtanRatio = q11EdgeS004G038082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G038082P08AtanRatio q11EdgeS004G038082P08AtanDown q11EdgeS004G038082P08AtanUp q11EdgeS004G038082P08AtanH0 q11EdgeS004G038082P08AtanP6 q11EdgeS004G038082P08AtanSeries
    q11EdgeS004G038082P08AtanDown_exact q11EdgeS004G038082P08AtanUp_exact q11EdgeS004G038082P08AtanH0_exact q11EdgeS004G038082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082P08AtanDown = N3.frac (-48559571531) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G038082P08AtanUp = N3.frac (-97119143061) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G038082P08AtanH0 = N3.frac (8715170392771281206235492442509969289180809923641560356798583226989413557824060324728817775630463838007021085050753383037) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_cb42096194d1da3c
  have hBridge7 : q11EdgeS004G038082P08AtanP6 = N3.frac (171908817373479499477936893618156818286753571817407421031380023531977476272853028958275135896715406554880825411515479150676047761) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_361f36867bab1d3c
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-48559571531 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48559571530 rfl
  have hBridge11 : q11EdgeS004G038082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-48559571531 : Int) * (8715170392771281206235492442509969289180809923641560356798583226989413557824060324728817775630463838007021085050753383037 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-423204940092630395056708358493072758878588763879586998150414684370449237440898662051528114952791817364410736859747293669025443519647 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G038082P08AtanDown * q11EdgeS004G038082P08AtanH0) = N3.frac (-423204940092630395056708358493072758878588763879586998150414684370449237440898662051528114952791817364410736859747293669025443519647) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G038082P08AtanDown) = N3.frac (48559571531) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-48559571531) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (48559571531 : Int) * (171908817373479499477936893618156818286753571817407421031380023531977476272853028958275135896715406554880825411515479150676047761 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (8347818514057093297260953741954823417970978940437141332543532048345523524952461933149375875955297612551481718750808420930992668258651892091 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G038082P08AtanDown) * q11EdgeS004G038082P08AtanP6) = N3.frac (8347818514057093297260953741954823417970978940437141332543532048345523524952461933149375875955297612551481718750808420930992668258651892091) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (8347818514057093297260953741954823417970978940437141332543532048345523524952461933149375875955297612551481718750808420930992668258651892091 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (8347818514057093297260953741954823417970978940437141332543532048345523524952461933149375875955297612551481718750808420930992668258651892091 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G038082P08AtanDown) * q11EdgeS004G038082P08AtanP6) / (13 : Rat)) = N3.frac (8347818514057093297260953741954823417970978940437141332543532048345523524952461933149375875955297612551481718750808420930992668258651892091) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-423204940092630395056708358493072758878588763879586998150414684370449237440898662051528114952791817364410736859747293669025443519647 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (8347818514057093297260953741954823417970978940437141332543532048345523524952461933149375875955297612551481718750808420930992668258651892091 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1662775981965969452815189238639789715526792710915077151193661822475496188553158410511570743949670597543020423383594181051596629852259563519564266178457874899 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G038082P08AtanDown * q11EdgeS004G038082P08AtanH0) - (((-q11EdgeS004G038082P08AtanDown) * q11EdgeS004G038082P08AtanP6) / (13 : Rat))) = N3.frac (-1662775981965969452815189238639789715526792710915077151193661822475496188553158410511570743949670597543020423383594181051596629852259563519564266178457874899) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-423204940092630395056708358493072758878588763879586998150414684370449237440898662051528114952791817364410736859747293669025443519647 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (8347818514057093297260953741954823417970978940437141332543532048345523524952461933149375875955297612551481718750808420930992668258651892091 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1662775981965911602432886822983239697117360963988790612309604593086061661876063376033542823388473872368200053171139199283285686749902511740373233720845684269 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G038082P08AtanDown * q11EdgeS004G038082P08AtanH0) + (((-q11EdgeS004G038082P08AtanDown) * q11EdgeS004G038082P08AtanP6) / (13 : Rat))) = N3.frac (-1662775981965911602432886822983239697117360963988790612309604593086061661876063376033542823388473872368200053171139199283285686749902511740373233720845684269) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-97119143061 : Int) * 549755813888 - (-48559571531 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS004G038082P08AtanUp - q11EdgeS004G038082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-1662775981965911602432886822983239697117360963988790612309604593086061661876063376033542823388473872368200053171139199283285686749902511740373233720845684269 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1662775981948746177207180784157240667916185039154507701746086084115059376079392859679156062846686862063940410124155019093788157290878408461018553445989502509 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G038082P08AtanDown * q11EdgeS004G038082P08AtanH0) + (((-q11EdgeS004G038082P08AtanDown) * q11EdgeS004G038082P08AtanP6) / (13 : Rat))) + (q11EdgeS004G038082P08AtanUp - q11EdgeS004G038082P08AtanDown)) = N3.frac (-1662775981948746177207180784157240667916185039154507701746086084115059376079392859679156062846686862063940410124155019093788157290878408461018553445989502509) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G038082P08AtanSeries.lo = N3.frac (-1662775981965969452815189238639789715526792710915077151193661822475496188553158410511570743949670597543020423383594181051596629852259563519564266178457874899) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_63644d1bf11d749e
  have hBridge53 : q11EdgeS004G038082P08AtanSeries.hi = N3.frac (-1662775981948746177207180784157240667916185039154507701746086084115059376079392859679156062846686862063940410124155019093788157290878408461018553445989502509) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b434b945fd8a116b
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-1662775981965969452815189238639789715526792710915077151193661822475496188553158410511570743949670597543020423383594181051596629852259563519564266178457874899 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-1662775981965969452815189238639789715526792710915077151193661822475496188553158410511570743949670597543020423383594181051596629852259563519564266178457874899 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G038082P08AtanDown * q11EdgeS004G038082P08AtanH0) - (((-q11EdgeS004G038082P08AtanDown) * q11EdgeS004G038082P08AtanP6) / (13 : Rat))) = q11EdgeS004G038082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-1662775981948746177207180784157240667916185039154507701746086084115059376079392859679156062846686862063940410124155019093788157290878408461018553445989502509 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-1662775981948746177207180784157240667916185039154507701746086084115059376079392859679156062846686862063940410124155019093788157290878408461018553445989502509 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G038082P08AtanDown * q11EdgeS004G038082P08AtanH0) + (((-q11EdgeS004G038082P08AtanDown) * q11EdgeS004G038082P08AtanP6) / (13 : Rat))) + (q11EdgeS004G038082P08AtanUp - q11EdgeS004G038082P08AtanDown)) = q11EdgeS004G038082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_f1eb50deed58032d : q11EdgeS004G038082P08AtanShifted.lo = N3.frac (675956383290218279251851187505403441802330086787092329382228126889194845846390225086093951144267798986606534404212776792177878572380567981256234709366708558877445302162589) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G038082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_eb1ff965abefae58 : q11EdgeS004G038082P08AtanShifted.hi = N3.frac (135191276658372163762565100612842397698826897644339969850129180301923252496654920567888053029088200907563078133035399121995732898490557486127952440026463212817877203804743) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G038082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P08AtanShifted_exact : atanS q11EdgeS004G038082P08AtanReduced = q11EdgeS004G038082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G038082P08AtanReduced q11EdgeS004G038082P08AtanRatio q11EdgeS004G038082P08AtanIndex q11EdgeS004G038082P08AtanSeries q11EdgeS004G038082P08AtanShifted
    q11EdgeS004G038082P08AtanIndex_exact q11EdgeS004G038082P08AtanRatio_exact q11EdgeS004G038082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G038082P08AtanSeries.lo = N3.frac (-1662775981965969452815189238639789715526792710915077151193661822475496188553158410511570743949670597543020423383594181051596629852259563519564266178457874899) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_63644d1bf11d749e
  have hBridge9 : q11EdgeS004G038082P08AtanSeries.hi = N3.frac (-1662775981948746177207180784157240667916185039154507701746086084115059376079392859679156062846686862063940410124155019093788157290878408461018553445989502509) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b434b945fd8a116b
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-1662775981965969452815189238639789715526792710915077151193661822475496188553158410511570743949670597543020423383594181051596629852259563519564266178457874899 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (675956383290218279251851187505403441802330086787092329382228126889194845846390225086093951144267798986606534404212776792177878572380567981256234709366708558877445302162589 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G038082P08AtanSeries.lo) = N3.frac (675956383290218279251851187505403441802330086787092329382228126889194845846390225086093951144267798986606534404212776792177878572380567981256234709366708558877445302162589) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-1662775981948746177207180784157240667916185039154507701746086084115059376079392859679156062846686862063940410124155019093788157290878408461018553445989502509 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (135191276658372163762565100612842397698826897644339969850129180301923252496654920567888053029088200907563078133035399121995732898490557486127952440026463212817877203804743 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G038082P08AtanSeries.hi) = N3.frac (135191276658372163762565100612842397698826897644339969850129180301923252496654920567888053029088200907563078133035399121995732898490557486127952440026463212817877203804743) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G038082P08AtanShifted.lo = N3.frac (675956383290218279251851187505403441802330086787092329382228126889194845846390225086093951144267798986606534404212776792177878572380567981256234709366708558877445302162589) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f1eb50deed58032d
  have hBridge21 : q11EdgeS004G038082P08AtanShifted.hi = N3.frac (135191276658372163762565100612842397698826897644339969850129180301923252496654920567888053029088200907563078133035399121995732898490557486127952440026463212817877203804743) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eb1ff965abefae58
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (675956383290218279251851187505403441802330086787092329382228126889194845846390225086093951144267798986606534404212776792177878572380567981256234709366708558877445302162589 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (675956383290218279251851187505403441802330086787092329382228126889194845846390225086093951144267798986606534404212776792177878572380567981256234709366708558877445302162589 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G038082P08AtanSeries.lo) = q11EdgeS004G038082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (135191276658372163762565100612842397698826897644339969850129180301923252496654920567888053029088200907563078133035399121995732898490557486127952440026463212817877203804743 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (135191276658372163762565100612842397698826897644339969850129180301923252496654920567888053029088200907563078133035399121995732898490557486127952440026463212817877203804743 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G038082P08AtanSeries.hi) = q11EdgeS004G038082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G038082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_8d9edff53a31471f : q11EdgeS004G038082P08AtanPositive.lo = N3.frac (675956383290218279251851187505403441802330086787092329382228126889194845846390225086093951144267798986606534404212776792177878572380567981256234709366708558877445302162589) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G038082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5634b8bc89d95508 : q11EdgeS004G038082P08AtanPositive.hi = N3.frac (135191276658372163762565100612842397698826897644339969850129180301923252496654920567888053029088200907563078133035399121995732898490557486127952440026463212817877203804743) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G038082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P08AtanPositive_exact : atanP q11EdgeS004G038082P08AtanMagnitude = q11EdgeS004G038082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G038082P08AtanMagnitude q11EdgeS004G038082P08AtanReduced q11EdgeS004G038082P08AtanShifted q11EdgeS004G038082P08AtanPositive
    q11EdgeS004G038082P08AtanReduced_exact q11EdgeS004G038082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082P08AtanMagnitude = N3.frac (115903231118438717231) (293977863770000000000) := rfl
  have hInt5 : 0 < (293977863770000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293977863769999999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (115903231118438717231 : Int) * 1 ≤ (1 : Int) * 293977863770000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 178074632651561282769 rfl
  have hBridge8 : q11EdgeS004G038082P08AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G038082P08AtanShifted.lo = N3.frac (675956383290218279251851187505403441802330086787092329382228126889194845846390225086093951144267798986606534404212776792177878572380567981256234709366708558877445302162589) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f1eb50deed58032d
  have hBridge10 : q11EdgeS004G038082P08AtanShifted.hi = N3.frac (135191276658372163762565100612842397698826897644339969850129180301923252496654920567888053029088200907563078133035399121995732898490557486127952440026463212817877203804743) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eb1ff965abefae58
  have hBridge11 : q11EdgeS004G038082P08AtanPositive.lo = N3.frac (675956383290218279251851187505403441802330086787092329382228126889194845846390225086093951144267798986606534404212776792177878572380567981256234709366708558877445302162589) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8d9edff53a31471f
  have hBridge12 : q11EdgeS004G038082P08AtanPositive.hi = N3.frac (135191276658372163762565100612842397698826897644339969850129180301923252496654920567888053029088200907563078133035399121995732898490557486127952440026463212817877203804743) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5634b8bc89d95508
  have hInt13 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (675956383290218279251851187505403441802330086787092329382228126889194845846390225086093951144267798986606534404212776792177878572380567981256234709366708558877445302162589 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (675956383290218279251851187505403441802330086787092329382228126889194845846390225086093951144267798986606534404212776792177878572380567981256234709366708558877445302162589 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G038082P08AtanShifted.lo = q11EdgeS004G038082P08AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt19 : (135191276658372163762565100612842397698826897644339969850129180301923252496654920567888053029088200907563078133035399121995732898490557486127952440026463212817877203804743 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (135191276658372163762565100612842397698826897644339969850129180301923252496654920567888053029088200907563078133035399121995732898490557486127952440026463212817877203804743 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G038082P08AtanShifted.hi = q11EdgeS004G038082P08AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G038082P08AtanValue_exact : atanI q11EdgeS004G038082P08AtanArgument = q11EdgeS004G038082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G038082P08AtanArgument q11EdgeS004G038082P08AtanMagnitude q11EdgeS004G038082P08AtanPositive q11EdgeS004G038082P08AtanValue
    q11EdgeS004G038082P08AtanMagnitude_exact q11EdgeS004G038082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082P08AtanArgument = N3.frac (115903231118438717231) (293977863770000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (293977863770000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293977863769999999999 rfl
  have hInt7 : (0 : Int) * 293977863770000000000 ≤ (115903231118438717231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 115903231118438717231 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G038082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G038082P08AtanPositive.lo = N3.frac (675956383290218279251851187505403441802330086787092329382228126889194845846390225086093951144267798986606534404212776792177878572380567981256234709366708558877445302162589) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8d9edff53a31471f
  have hBridge10 : q11EdgeS004G038082P08AtanPositive.hi = N3.frac (135191276658372163762565100612842397698826897644339969850129180301923252496654920567888053029088200907563078133035399121995732898490557486127952440026463212817877203804743) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5634b8bc89d95508
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (412918195293 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (675956383290218279251851187505403441802330086787092329382228126889194845846390225086093951144267798986606534404212776792177878572380567981256234709366708558877445302162589 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1443310346917225156007834727573745057056203235340906216360235298866801404965059415310952400024087458047648037497658977324646768941213753237003541763563019473192404400472064 rfl
  have hInt13 : (675956383290218279251851187505403441802330086787092329382228126889194845846390225086093951144267798986606534404212776792177878572380567981256234709366708558877445302162589 : Int) * 1099511627776 < ((412918195293 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 356614945229768380793241076791479598847100487364292189917533984286156930716685766875533211655848488715800335140597167677919043084047569151756022753812980526807595599527935 rfl
  have hBridge14 : (rdn q11EdgeS004G038082P08AtanPositive.lo) = N3.frac (412918195293) 1099511627776 := root129_rdn_cert (412918195293 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((412918195295 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (135191276658372163762565100612842397698826897644339969850129180301923252496654920567888053029088200907563078133035399121995732898490557486127952440026463212817877203804743 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 289875280228715544759965430291055524223912660569999303318703670645294554794000354320807519533928076664835388902359064758557759036944236388156378755858072188236276399341567 rfl
  have hInt17 : (135191276658372163762565100612842397698826897644339969850129180301923252496654920567888053029088200907563078133035399121995732898490557486127952440026463212817877203804743 : Int) * 1099511627776 ≤ (412918195295 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 70109778200683162600249730581989406956748083971040377936850185985297112342348682116489602802059112687854285625292164241955403368108028089595534147617127811763723600658432 rfl
  have hBridge18 : (rup q11EdgeS004G038082P08AtanPositive.hi) = N3.frac (412918195295) 1099511627776 := root129_rup_cert (412918195295 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G038082P08AtanValue.lo = N3.frac (412918195293) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G038082P08AtanValue.hi = N3.frac (412918195295) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (412918195293 : Int) * 1099511627776 = (412918195293 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G038082P08AtanPositive.lo) = q11EdgeS004G038082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (412918195295 : Int) * 1099511627776 = (412918195295 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G038082P08AtanPositive.hi) = q11EdgeS004G038082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G038082P08 : EV := ⟨⟨((29314008825 : Rat) / 1099511627776), ((29314008829 : Rat) / 1099511627776)⟩, ⟨((482838927 : Rat) / 4294967296), ((61803382657 : Rat) / 549755813888)⟩, ⟨((412918195293 : Rat) / 1099511627776), ((412918195295 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G038082P08AtU_exact : edge q11EdgeS004G038082P08U q11EdgeS004G038082Y = q11EdgeS004G038082P08 := by
  refine q11Edge082_exact q11EdgeS004G038082P08U q11EdgeS004G038082Y q11EdgeS004G038082P08LogArgument q11EdgeS004G038082P08AtanArgument q11EdgeS004G038082P08LogValue q11EdgeS004G038082P08AtanValue q11EdgeS004G038082P08
    q11EdgeS004G038082P08LogArgument_exact q11EdgeS004G038082P08AtanArgument_exact q11EdgeS004G038082P08LogValue_exact q11EdgeS004G038082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082P08U = N3.frac (115903231118438717231) (282400206314498845000) := rfl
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
  have hInt16 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt17 : 0 < (282400206314498845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 282400206314498844999 rfl
  have hInt18 : (0 : Int) * 282400206314498845000 ≤ (115903231118438717231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 115903231118438717231 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G038082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (56480041262899769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56480041262899768 rfl
  have hInt22 : (0 : Int) * 56480041262899769 ≤ (58795572754000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58795572754000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G038082P08LogValue.lo = N3.frac (482838927) (2147483648) := rfl
  have hBridge25 : q11EdgeS004G038082P08LogValue.hi = N3.frac (61803382657) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (482838927 : Int) * (4294967296 : Int) = (482838927 : Int) * 2 * 2147483648 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P08LogValue.lo) = N3.frac (482838927) (4294967296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (61803382657 : Int) * (549755813888 : Int) = (61803382657 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P08LogValue.hi) = N3.frac (61803382657) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G038082P08AtanValue.lo = N3.frac (412918195293) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G038082P08AtanValue.hi = N3.frac (412918195295) (1099511627776) := rfl
  have hInt38 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((482838927 : Int) * 1 - (1 : Int) * 4294967296) * (4294967296 : Int) = (-3812128369 : Int) * 4294967296 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P08LogValue.lo) - (1 : Rat)) = N3.frac (-3812128369) (4294967296) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1212899650504425229904773120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (115903231118438717231 : Int) * (-3812128369 : Int) * (1212899650504425229904773120000 : Int) = (-441837995405363832944264226239 : Int) * 282400206314498845000 * 4294967296 := rfl
  have hBridge47 : (q11EdgeS004G038082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P08LogValue.lo) - (1 : Rat))) = N3.frac (-441837995405363832944264226239) (1212899650504425229904773120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (56480041262899769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (485159860201770091961909248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (58795572754000000 : Int) * (412918195293 : Int) * (485159860201770091961909248 : Int) = (189670014006249701929078125 : Int) * 56480041262899769 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G038082Y * q11EdgeS004G038082P08AtanValue.lo) = N3.frac (189670014006249701929078125) (485159860201770091961909248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1212899650504425229904773120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (485159860201770091961909248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1212899650504425229904773120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-441837995405363832944264226239 : Int) * 485159860201770091961909248 + (189670014006249701929078125 : Int) * 1212899650504425229904773120000) * (1212899650504425229904773120000 : Int) = (32337039610260421878431086261 : Int) * 1212899650504425229904773120000 * 485159860201770091961909248 := rfl
  have hBridge57 : ((q11EdgeS004G038082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082P08AtanValue.lo)) = N3.frac (32337039610260421878431086261) (1212899650504425229904773120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((61803382657 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-487952431231 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P08LogValue.hi) - (1 : Rat)) = N3.frac (-487952431231) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (155251155264566429427810959360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (115903231118438717231 : Int) * (-487952431231 : Int) * (155251155264566429427810959360000 : Int) = (-56555263411770667385747382241361 : Int) * 282400206314498845000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G038082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P08LogValue.hi) - (1 : Rat))) = N3.frac (-56555263411770667385747382241361) (155251155264566429427810959360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (56480041262899769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (485159860201770091961909248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (58795572754000000 : Int) * (412918195295 : Int) * (485159860201770091961909248 : Int) = (189670014007168382753359375 : Int) * 56480041262899769 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G038082Y * q11EdgeS004G038082P08AtanValue.hi) = N3.frac (189670014007168382753359375) (485159860201770091961909248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (155251155264566429427810959360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (485159860201770091961909248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (155251155264566429427810959360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-56555263411770667385747382241361 : Int) * 485159860201770091961909248 + (189670014007168382753359375 : Int) * 155251155264566429427810959360000) * (155251155264566429427810959360000 : Int) = (4139141070523215095327617758639 : Int) * 155251155264566429427810959360000 * 485159860201770091961909248 := rfl
  have hBridge77 : ((q11EdgeS004G038082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082P08AtanValue.hi)) = N3.frac (4139141070523215095327617758639) (155251155264566429427810959360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1212899650504425229904773120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (29314008825 : Int) * 1212899650504425229904773120000 ≤ (32337039610260421878431086261 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 608288199841074090569195585536 rfl
  have hInt80 : (32337039610260421878431086261 : Int) * 1099511627776 < ((29314008825 : Int)+1) * 1212899650504425229904773120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 604611450663351139335577534463 rfl
  have hBridge81 : (rdn ((q11EdgeS004G038082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082P08AtanValue.lo))) = N3.frac (29314008825) 1099511627776 := root129_rdn_cert (29314008825 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (155251155264566429427810959360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((29314008829 : Int)-1) * 155251155264566429427810959360000 < (4139141070523215095327617758639 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62776453621354562415302346276863 rfl
  have hInt84 : (4139141070523215095327617758639 : Int) * 1099511627776 ≤ (29314008829 : Int) * 155251155264566429427810959360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 92474701643211867012508613083136 rfl
  have hBridge85 : (rup ((q11EdgeS004G038082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082P08AtanValue.hi))) = N3.frac (29314008829) 1099511627776 := root129_rup_cert (29314008829 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G038082P08.g.lo = N3.frac (29314008825) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (29314008825 : Int) * 1099511627776 = (29314008825 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G038082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082P08AtanValue.lo))) = q11EdgeS004G038082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G038082P08.g.hi = N3.frac (29314008829) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (29314008829 : Int) * 1099511627776 = (29314008829 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G038082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082P08AtanValue.hi))) = q11EdgeS004G038082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G038082P08.l.lo = N3.frac (482838927) (4294967296) := rfl
  have hInt97 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (482838927 : Int) * 4294967296 = (482838927 : Int) * 4294967296 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P08LogValue.lo) = q11EdgeS004G038082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G038082P08.l.hi = N3.frac (61803382657) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (61803382657 : Int) * 549755813888 = (61803382657 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P08LogValue.hi) = q11EdgeS004G038082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G038082P08.a.lo = N3.frac (412918195293) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (412918195293 : Int) * 1099511627776 = (412918195293 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G038082P08AtanValue.lo = q11EdgeS004G038082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G038082P08.a.hi = N3.frac (412918195295) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (412918195295 : Int) * 1099511627776 = (412918195295 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G038082P08AtanValue.hi = q11EdgeS004G038082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G038082P08_exact : edge (q11EdgeS004G038082X - pinnedEdge 8) q11EdgeS004G038082Y = q11EdgeS004G038082P08 := by
  rw [q11EdgeS004G038082P08U_exact]
  exact q11EdgeS004G038082P08AtU_exact

end Li2Lean.P0.Q11Data
end
