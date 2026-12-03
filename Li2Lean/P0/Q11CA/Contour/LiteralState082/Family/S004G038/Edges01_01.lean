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
def q11EdgeS004G038082P01U : Rat := ((181501705821812603303 : Rat) / 141200103157249422500)
def q11EdgeS004G038082P01LogArgument : Rat := ((54548615312920972708567218177654046509809 : Rat) / 19937469131617878332108415876583506250000)
def q11EdgeS004G038082P01AtanArgument : Rat := ((181501705821812603303 : Rat) / 146988931885000000000)
theorem q11EdgeS004G038082P01U_exact : q11EdgeS004G038082X - pinnedEdge 1 = q11EdgeS004G038082P01U := by
  have hBridge1 : q11EdgeS004G038082X = N3.frac (468903489011562273481) (282400206314498845000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (141200103157249422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((468903489011562273481 : Int) * 32 - (12 : Int) * 282400206314498845000) * (141200103157249422500 : Int) = (181501705821812603303 : Int) * 282400206314498845000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G038082X - pinnedEdge 1) = N3.frac (181501705821812603303) (141200103157249422500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G038082P01U = N3.frac (181501705821812603303) (141200103157249422500) := rfl
  have hInt9 : (141200103157249422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (141200103157249422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (181501705821812603303 : Int) * 141200103157249422500 = (181501705821812603303 : Int) * 141200103157249422500 := rfl
  have hBridge12 : (q11EdgeS004G038082X - pinnedEdge 1) = q11EdgeS004G038082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G038082P01LogArgument_exact : q11EdgeS004G038082P01U ^ 2 + q11EdgeS004G038082Y ^ 2 = q11EdgeS004G038082P01LogArgument := by
  have hBridge1 : q11EdgeS004G038082P01U = N3.frac (181501705821812603303) (141200103157249422500) := rfl
  have hInt2 : (141200103157249422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (141200103157249422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19937469131617878332108415876583506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (181501705821812603303 : Int) * (181501705821812603303 : Int) * (19937469131617878332108415876583506250000 : Int) = (32942869216227803055342218177654046509809 : Int) * 141200103157249422500 * 141200103157249422500 := rfl
  have hBridge6 : (q11EdgeS004G038082P01U * q11EdgeS004G038082P01U) = N3.frac (32942869216227803055342218177654046509809) (19937469131617878332108415876583506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P01U ^ 2) = (q11EdgeS004G038082P01U * q11EdgeS004G038082P01U) := pow_two q11EdgeS004G038082P01U
  have hBridge8 : (q11EdgeS004G038082P01U ^ 2) = N3.frac (32942869216227803055342218177654046509809) (19937469131617878332108415876583506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082Y = N3.frac (58795572754000000) (56480041262899769) := rfl
  have hInt10 : (56480041262899769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (56480041262899769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3189995061058860533137346540253361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58795572754000000 : Int) * (58795572754000000 : Int) * (3189995061058860533137346540253361 : Int) = (3456919375470907144516000000000000 : Int) * 56480041262899769 * 56480041262899769 := rfl
  have hBridge14 : (q11EdgeS004G038082Y * q11EdgeS004G038082Y) = N3.frac (3456919375470907144516000000000000) (3189995061058860533137346540253361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G038082Y ^ 2) = (q11EdgeS004G038082Y * q11EdgeS004G038082Y) := pow_two q11EdgeS004G038082Y
  have hBridge16 : (q11EdgeS004G038082Y ^ 2) = N3.frac (3456919375470907144516000000000000) (3189995061058860533137346540253361) := hBridge15.trans hBridge14
  have hInt17 : (19937469131617878332108415876583506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3189995061058860533137346540253361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (19937469131617878332108415876583506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((32942869216227803055342218177654046509809 : Int) * 3189995061058860533137346540253361 + (3456919375470907144516000000000000 : Int) * 19937469131617878332108415876583506250000) * (19937469131617878332108415876583506250000 : Int) = (54548615312920972708567218177654046509809 : Int) * 19937469131617878332108415876583506250000 * 3189995061058860533137346540253361 := rfl
  have hBridge21 : ((q11EdgeS004G038082P01U ^ 2) + (q11EdgeS004G038082Y ^ 2)) = N3.frac (54548615312920972708567218177654046509809) (19937469131617878332108415876583506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G038082P01LogArgument = N3.frac (54548615312920972708567218177654046509809) (19937469131617878332108415876583506250000) := rfl
  have hInt23 : (19937469131617878332108415876583506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (19937469131617878332108415876583506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54548615312920972708567218177654046509809 : Int) * 19937469131617878332108415876583506250000 = (54548615312920972708567218177654046509809 : Int) * 19937469131617878332108415876583506250000 := rfl
  have hBridge26 : ((q11EdgeS004G038082P01U ^ 2) + (q11EdgeS004G038082Y ^ 2)) = q11EdgeS004G038082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G038082P01AtanArgument_exact : q11EdgeS004G038082P01U / q11EdgeS004G038082Y = q11EdgeS004G038082P01AtanArgument := by
  have hBridge1 : q11EdgeS004G038082P01U = N3.frac (181501705821812603303) (141200103157249422500) := rfl
  have hBridge2 : q11EdgeS004G038082Y = N3.frac (58795572754000000) (56480041262899769) := rfl
  have hInt3 : (141200103157249422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (56480041262899769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (146988931885000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (58795572754000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (181501705821812603303 : Int) * 56480041262899769 * (146988931885000000000 : Int) = (181501705821812603303 : Int) * 141200103157249422500 * (58795572754000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G038082P01U / q11EdgeS004G038082Y) = N3.frac (181501705821812603303) (146988931885000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G038082P01AtanArgument = N3.frac (181501705821812603303) (146988931885000000000) := rfl
  have hInt10 : (146988931885000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (146988931885000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (181501705821812603303 : Int) * 146988931885000000000 = (181501705821812603303 : Int) * 146988931885000000000 := rfl
  have hBridge13 : (q11EdgeS004G038082P01U / q11EdgeS004G038082Y) = q11EdgeS004G038082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G038082P01LogK : Int := 2
def q11EdgeS004G038082P01LogDown : Rat := ((752061814111 : Rat) / 1099511627776)
def q11EdgeS004G038082P01LogUp : Rat := ((23501931691 : Rat) / 34359738368)
def q11EdgeS004G038082P01LogY : Rat := ((-347449813665 : Rat) / 1851573441887)
theorem q11EdgeS004G038082P01LogK_exact : logRed q11EdgeS004G038082P01LogArgument = q11EdgeS004G038082P01LogK := by
  have hBridge1 : q11EdgeS004G038082P01LogArgument = N3.frac (54548615312920972708567218177654046509809) (19937469131617878332108415876583506250000) := rfl
  have hInt2 : (19937469131617878332108415876583506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (8412472546001087929664572378210189303089 : Int) * 54548615312920972708567218177654046509809 + (-23016398205456907714114138296598167593522 : Int) * 19937469131617878332108415876583506250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G038082P01LogArgument.num = (54548615312920972708567218177654046509809 : Int) ∧ q11EdgeS004G038082P01LogArgument.den = (19937469131617878332108415876583506250000 : Nat) := N3.canonical hInt2 (8412472546001087929664572378210189303089) (-23016398205456907714114138296598167593522) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 54548615312920972708567218177654046509809 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (54548615312920972708567218177654046509809 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 54548615312920972708567218177654046509809 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 133 ≤ 19937469131617878332108415876583506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (19937469131617878332108415876583506250000 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 19937469131617878332108415876583506250000 = 133 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (19937469131617878332108415876583506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54548615312920972708567218177654046509809 : Int) * 1 * (79749876526471513328433663506334025000000 : Int) = (54548615312920972708567218177654046509809 : Int) * 19937469131617878332108415876583506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G038082P01LogArgument / pow2z (2 : Int)) = N3.frac (54548615312920972708567218177654046509809) (79749876526471513328433663506334025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (79749876526471513328433663506334025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79749876526471513328433663506334024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (54548615312920972708567218177654046509809 : Int) * 3 ≤ (4 : Int) * 79749876526471513328433663506334025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 155353660167123135188032999492373960470573 rfl
  have hBridge42 : (q11EdgeS004G038082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (79749876526471513328433663506334025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79749876526471513328433663506334024999999 rfl
  have hInt45 : (2 : Int) * 79749876526471513328433663506334025000000 ≤ (54548615312920972708567218177654046509809 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4146092885819891468834327520294089529427 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G038082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 133 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G038082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G038082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 54548615312920972708567218177654046509809 : Int) - (Nat.log2 19937469131617878332108415876583506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G038082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G038082P01LogDown_exact : rdn (q11EdgeS004G038082P01LogArgument / pow2z q11EdgeS004G038082P01LogK) = q11EdgeS004G038082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G038082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G038082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G038082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P01LogArgument = N3.frac (54548615312920972708567218177654046509809) (19937469131617878332108415876583506250000) := rfl
  have hInt10 : (19937469131617878332108415876583506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54548615312920972708567218177654046509809 : Int) * 1 * (79749876526471513328433663506334025000000 : Int) = (54548615312920972708567218177654046509809 : Int) * 19937469131617878332108415876583506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082P01LogArgument / pow2z q11EdgeS004G038082P01LogK) = N3.frac (54548615312920972708567218177654046509809) (79749876526471513328433663506334025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (79749876526471513328433663506334025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (752061814111 : Int) * 79749876526471513328433663506334025000000 ≤ (54548615312920972708567218177654046509809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10156680500676984529233046368878365854784 rfl
  have hInt18 : (54548615312920972708567218177654046509809 : Int) * 1099511627776 < ((752061814111 : Int)+1) * 79749876526471513328433663506334025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69593196025794528799200617137455659145215 rfl
  have hBridge19 : (rdn (q11EdgeS004G038082P01LogArgument / pow2z q11EdgeS004G038082P01LogK)) = N3.frac (752061814111) 1099511627776 := root129_rdn_cert (752061814111 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G038082P01LogDown = N3.frac (752061814111) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (752061814111 : Int) * 1099511627776 = (752061814111 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G038082P01LogArgument / pow2z q11EdgeS004G038082P01LogK)) = q11EdgeS004G038082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G038082P01LogUp_exact : rup (q11EdgeS004G038082P01LogArgument / pow2z q11EdgeS004G038082P01LogK) = q11EdgeS004G038082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G038082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G038082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G038082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P01LogArgument = N3.frac (54548615312920972708567218177654046509809) (19937469131617878332108415876583506250000) := rfl
  have hInt10 : (19937469131617878332108415876583506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54548615312920972708567218177654046509809 : Int) * 1 * (79749876526471513328433663506334025000000 : Int) = (54548615312920972708567218177654046509809 : Int) * 19937469131617878332108415876583506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082P01LogArgument / pow2z q11EdgeS004G038082P01LogK) = N3.frac (54548615312920972708567218177654046509809) (79749876526471513328433663506334025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (79749876526471513328433663506334025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((752061814112 : Int)-1) * 79749876526471513328433663506334025000000 < (54548615312920972708567218177654046509809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10156680500676984529233046368878365854783 rfl
  have hInt18 : (54548615312920972708567218177654046509809 : Int) * 1099511627776 ≤ (752061814112 : Int) * 79749876526471513328433663506334025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69593196025794528799200617137455659145216 rfl
  have hBridge19 : (rup (q11EdgeS004G038082P01LogArgument / pow2z q11EdgeS004G038082P01LogK)) = N3.frac (752061814112) 1099511627776 := root129_rup_cert (752061814112 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G038082P01LogUp = N3.frac (23501931691) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (752061814112 : Int) * 34359738368 = (23501931691 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G038082P01LogArgument / pow2z q11EdgeS004G038082P01LogK)) = q11EdgeS004G038082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G038082P01LogY_exact : logCoordinate q11EdgeS004G038082P01LogDown = q11EdgeS004G038082P01LogY := by
  have hBridge1 : q11EdgeS004G038082P01LogDown = N3.frac (752061814111) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((752061814111 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-347449813665 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G038082P01LogDown - (1 : Rat)) = N3.frac (-347449813665) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((752061814111 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1851573441887 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G038082P01LogDown + (1 : Rat)) = N3.frac (1851573441887) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1851573441887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1851573441887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-347449813665 : Int) * 1099511627776 * (1851573441887 : Int) = (-347449813665 : Int) * 1099511627776 * (1851573441887 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G038082P01LogDown - (1 : Rat)) / (q11EdgeS004G038082P01LogDown + (1 : Rat))) = N3.frac (-347449813665) (1851573441887) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G038082P01LogDown = ((q11EdgeS004G038082P01LogDown - (1 : Rat)) / (q11EdgeS004G038082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G038082P01LogDown = N3.frac (-347449813665) (1851573441887) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G038082P01LogY = N3.frac (-347449813665) (1851573441887) := rfl
  have hInt23 : (1851573441887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1851573441887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-347449813665 : Int) * 1851573441887 = (-347449813665 : Int) * 1851573441887 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G038082P01LogDown = q11EdgeS004G038082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G038082P01LogH0 : Rat := ((36904323984322419194019093732684155426338723055223519032368190265722228994790354439691844164515990081371391704427050455541148 : Rat) / 36467009781534331312644493307244652841341996855983185485048151909465014454154832998242906256585334213315523826947216215423373)
def q11EdgeS004G038082P01LogH1 : Rat := ((10867525572228929484341422657678621241656134134376030546372457489820428145206059205973073084872917997 : Rat) / 31910934503544154751941878218922550977419947670634156875594687276117009430801615866109243998171186151)
def q11EdgeS004G038082P01LogH2 : Rat := ((3182913384506505195334144089765267877469038441877635040176729603626336668768 : Rat) / 15513378423553810750680933500416211857275157912295875317010526740568245894465)
def q11EdgeS004G038082P01LogH3 : Rat := ((132930396318823870804469741786713288131078690623671 : Rat) / 905012330813398349669385903490470435258963372654797)
def q11EdgeS004G038082P01LogH4 : Rat := ((38798058674856578413918484 : Rat) / 339404096859425904845956131)
def q11EdgeS004G038082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G038082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G038082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G038082P01LogP1 : Rat := ((120721373015843220732225 : Rat) / 3428324210701271766120769)
def q11EdgeS004G038082P01LogP2 : Rat := ((14573649902830359719323542333020004065153450625 : Rat) / 11753406893680498047654362382993122535830693151361)
def q11EdgeS004G038082P01LogP3 : Rat := ((1759351026121891163685343473478139405053935988738401053617997883890625 : Rat) / 40294489411828079871898528572509641187727682889080195628598770754722716609)
def q11EdgeS004G038082P01LogP4 : Rat := ((212391271490267353288978077719294739218893244267081558618529611749048279747577128344312890625 : Rat) / 138142573608416254337410728220443943625194578660753925868375269593580127406067601151988069256152321)
def q11EdgeS004G038082P01LogP5 : Rat := ((25640165910885792821939731613109985532687597744644608709400095646102094749323206006731954447345675801922318837890625 : Rat) / 473597529630315991073305107886294192744701257869911499805820154668376811092919909068089691643965379393708101648665145654849)
def q11EdgeS004G038082P01LogP6 : Rat := ((3095316033116151363795143418236903897248459545205846519458622168898107371897110913936007515550186542039519672440139858149540418886962890625 : Rat) / 1623645876959925238181040708337184848559239711888811526954142597099768241735188728776855962142060727381087775375695377667360782558320825668924458881)
theorem q11EdgeS004G038082P01LogH6_exact : hsum (q11EdgeS004G038082P01LogY ^ 2) 6 0 = q11EdgeS004G038082P01LogH6 := by
  have hBridge1 : q11EdgeS004G038082P01LogY = N3.frac (-347449813665) (1851573441887) := rfl
  have hInt2 : (1851573441887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1851573441887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3428324210701271766120769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-347449813665 : Int) * (-347449813665 : Int) * (3428324210701271766120769 : Int) = (120721373015843220732225 : Int) * 1851573441887 * 1851573441887 := rfl
  have hBridge6 : (q11EdgeS004G038082P01LogY * q11EdgeS004G038082P01LogY) = N3.frac (120721373015843220732225) (3428324210701271766120769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P01LogY ^ 2) = (q11EdgeS004G038082P01LogY * q11EdgeS004G038082P01LogY) := pow_two q11EdgeS004G038082P01LogY
  have hBridge8 : (q11EdgeS004G038082P01LogY ^ 2) = N3.frac (120721373015843220732225) (3428324210701271766120769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G038082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G038082P01LogH5_exact : hsum (q11EdgeS004G038082P01LogY ^ 2) 5 1 = q11EdgeS004G038082P01LogH5 := by
  have hBridge1 : q11EdgeS004G038082P01LogY = N3.frac (-347449813665) (1851573441887) := rfl
  have hInt2 : (1851573441887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1851573441887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3428324210701271766120769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-347449813665 : Int) * (-347449813665 : Int) * (3428324210701271766120769 : Int) = (120721373015843220732225 : Int) * 1851573441887 * 1851573441887 := rfl
  have hBridge6 : (q11EdgeS004G038082P01LogY * q11EdgeS004G038082P01LogY) = N3.frac (120721373015843220732225) (3428324210701271766120769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P01LogY ^ 2) = (q11EdgeS004G038082P01LogY * q11EdgeS004G038082P01LogY) := pow_two q11EdgeS004G038082P01LogY
  have hBridge8 : (q11EdgeS004G038082P01LogY ^ 2) = N3.frac (120721373015843220732225) (3428324210701271766120769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3428324210701271766120769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120721373015843220732225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3428324210701271766120769 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G038082P01LogY ^ 2) * q11EdgeS004G038082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G038082P01LogY ^ 2) * q11EdgeS004G038082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G038082P01LogY ^ 2) * q11EdgeS004G038082P01LogH6)) = q11EdgeS004G038082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082P01LogY ^ 2) 5 0 q11EdgeS004G038082P01LogH6 q11EdgeS004G038082P01LogH5 q11EdgeS004G038082P01LogH6_exact hBridge32
theorem q11EdgeS004G038082P01LogH4_exact : hsum (q11EdgeS004G038082P01LogY ^ 2) 4 2 = q11EdgeS004G038082P01LogH4 := by
  have hBridge1 : q11EdgeS004G038082P01LogY = N3.frac (-347449813665) (1851573441887) := rfl
  have hInt2 : (1851573441887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1851573441887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3428324210701271766120769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-347449813665 : Int) * (-347449813665 : Int) * (3428324210701271766120769 : Int) = (120721373015843220732225 : Int) * 1851573441887 * 1851573441887 := rfl
  have hBridge6 : (q11EdgeS004G038082P01LogY * q11EdgeS004G038082P01LogY) = N3.frac (120721373015843220732225) (3428324210701271766120769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P01LogY ^ 2) = (q11EdgeS004G038082P01LogY * q11EdgeS004G038082P01LogY) := pow_two q11EdgeS004G038082P01LogY
  have hBridge8 : (q11EdgeS004G038082P01LogY ^ 2) = N3.frac (120721373015843220732225) (3428324210701271766120769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P01LogH4 = N3.frac (38798058674856578413918484) (339404096859425904845956131) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3428324210701271766120769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37711566317713989427328459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120721373015843220732225 : Int) * (1 : Int) * (37711566317713989427328459 : Int) = (120721373015843220732225 : Int) * 3428324210701271766120769 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G038082P01LogY ^ 2) * q11EdgeS004G038082P01LogH5) = N3.frac (120721373015843220732225) (37711566317713989427328459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37711566317713989427328459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (339404096859425904845956131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37711566317713989427328459 + (120721373015843220732225 : Int) * 9) * (339404096859425904845956131 : Int) = (38798058674856578413918484 : Int) * 9 * 37711566317713989427328459 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G038082P01LogY ^ 2) * q11EdgeS004G038082P01LogH5)) = N3.frac (38798058674856578413918484) (339404096859425904845956131) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (339404096859425904845956131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (339404096859425904845956131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38798058674856578413918484 : Int) * 339404096859425904845956131 = (38798058674856578413918484 : Int) * 339404096859425904845956131 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G038082P01LogY ^ 2) * q11EdgeS004G038082P01LogH5)) = q11EdgeS004G038082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082P01LogY ^ 2) 4 1 q11EdgeS004G038082P01LogH5 q11EdgeS004G038082P01LogH4 q11EdgeS004G038082P01LogH5_exact hBridge32
theorem q11EdgeS004G038082P01LogH3_exact : hsum (q11EdgeS004G038082P01LogY ^ 2) 3 3 = q11EdgeS004G038082P01LogH3 := by
  have hBridge1 : q11EdgeS004G038082P01LogY = N3.frac (-347449813665) (1851573441887) := rfl
  have hInt2 : (1851573441887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1851573441887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3428324210701271766120769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-347449813665 : Int) * (-347449813665 : Int) * (3428324210701271766120769 : Int) = (120721373015843220732225 : Int) * 1851573441887 * 1851573441887 := rfl
  have hBridge6 : (q11EdgeS004G038082P01LogY * q11EdgeS004G038082P01LogY) = N3.frac (120721373015843220732225) (3428324210701271766120769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P01LogY ^ 2) = (q11EdgeS004G038082P01LogY * q11EdgeS004G038082P01LogY) := pow_two q11EdgeS004G038082P01LogY
  have hBridge8 : (q11EdgeS004G038082P01LogY ^ 2) = N3.frac (120721373015843220732225) (3428324210701271766120769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P01LogH3 = N3.frac (132930396318823870804469741786713288131078690623671) (905012330813398349669385903490470435258963372654797) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082P01LogH4 = N3.frac (38798058674856578413918484) (339404096859425904845956131) := rfl
  have hInt19 : (3428324210701271766120769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (339404096859425904845956131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (129287475830485478524197986212924347894137624664971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120721373015843220732225 : Int) * (38798058674856578413918484 : Int) * (129287475830485478524197986212924347894137624664971 : Int) = (520417212619770325753107939112705748134437994100 : Int) * 3428324210701271766120769 * 339404096859425904845956131 := rfl
  have hBridge23 : ((q11EdgeS004G038082P01LogY ^ 2) * q11EdgeS004G038082P01LogH4) = N3.frac (520417212619770325753107939112705748134437994100) (129287475830485478524197986212924347894137624664971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (129287475830485478524197986212924347894137624664971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (905012330813398349669385903490470435258963372654797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 129287475830485478524197986212924347894137624664971 + (520417212619770325753107939112705748134437994100 : Int) * 7) * (905012330813398349669385903490470435258963372654797 : Int) = (132930396318823870804469741786713288131078690623671 : Int) * 7 * 129287475830485478524197986212924347894137624664971 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G038082P01LogY ^ 2) * q11EdgeS004G038082P01LogH4)) = N3.frac (132930396318823870804469741786713288131078690623671) (905012330813398349669385903490470435258963372654797) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (905012330813398349669385903490470435258963372654797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (905012330813398349669385903490470435258963372654797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (132930396318823870804469741786713288131078690623671 : Int) * 905012330813398349669385903490470435258963372654797 = (132930396318823870804469741786713288131078690623671 : Int) * 905012330813398349669385903490470435258963372654797 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G038082P01LogY ^ 2) * q11EdgeS004G038082P01LogH4)) = q11EdgeS004G038082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082P01LogY ^ 2) 3 2 q11EdgeS004G038082P01LogH4 q11EdgeS004G038082P01LogH3 q11EdgeS004G038082P01LogH4_exact hBridge32
theorem q11EdgeS004G038082P01LogH2_exact : hsum (q11EdgeS004G038082P01LogY ^ 2) 2 4 = q11EdgeS004G038082P01LogH2 := by
  have hBridge1 : q11EdgeS004G038082P01LogY = N3.frac (-347449813665) (1851573441887) := rfl
  have hInt2 : (1851573441887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1851573441887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3428324210701271766120769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-347449813665 : Int) * (-347449813665 : Int) * (3428324210701271766120769 : Int) = (120721373015843220732225 : Int) * 1851573441887 * 1851573441887 := rfl
  have hBridge6 : (q11EdgeS004G038082P01LogY * q11EdgeS004G038082P01LogY) = N3.frac (120721373015843220732225) (3428324210701271766120769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P01LogY ^ 2) = (q11EdgeS004G038082P01LogY * q11EdgeS004G038082P01LogY) := pow_two q11EdgeS004G038082P01LogY
  have hBridge8 : (q11EdgeS004G038082P01LogY ^ 2) = N3.frac (120721373015843220732225) (3428324210701271766120769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P01LogH2 = N3.frac (3182913384506505195334144089765267877469038441877635040176729603626336668768) (15513378423553810750680933500416211857275157912295875317010526740568245894465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082P01LogH3 = N3.frac (132930396318823870804469741786713288131078690623671) (905012330813398349669385903490470435258963372654797) := rfl
  have hInt19 : (3428324210701271766120769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (905012330813398349669385903490470435258963372654797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3102675684710762150136186700083242371455031582459175063402105348113649178893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120721373015843220732225 : Int) * (132930396318823870804469741786713288131078690623671 : Int) * (3102675684710762150136186700083242371455031582459175063402105348113649178893 : Int) = (16047539959148609039591477936405101202801371883691995354924851102537497975 : Int) * 3428324210701271766120769 * 905012330813398349669385903490470435258963372654797 := rfl
  have hBridge23 : ((q11EdgeS004G038082P01LogY ^ 2) * q11EdgeS004G038082P01LogH3) = N3.frac (16047539959148609039591477936405101202801371883691995354924851102537497975) (3102675684710762150136186700083242371455031582459175063402105348113649178893) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3102675684710762150136186700083242371455031582459175063402105348113649178893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15513378423553810750680933500416211857275157912295875317010526740568245894465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3102675684710762150136186700083242371455031582459175063402105348113649178893 + (16047539959148609039591477936405101202801371883691995354924851102537497975 : Int) * 5) * (15513378423553810750680933500416211857275157912295875317010526740568245894465 : Int) = (3182913384506505195334144089765267877469038441877635040176729603626336668768 : Int) * 5 * 3102675684710762150136186700083242371455031582459175063402105348113649178893 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G038082P01LogY ^ 2) * q11EdgeS004G038082P01LogH3)) = N3.frac (3182913384506505195334144089765267877469038441877635040176729603626336668768) (15513378423553810750680933500416211857275157912295875317010526740568245894465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15513378423553810750680933500416211857275157912295875317010526740568245894465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15513378423553810750680933500416211857275157912295875317010526740568245894465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3182913384506505195334144089765267877469038441877635040176729603626336668768 : Int) * 15513378423553810750680933500416211857275157912295875317010526740568245894465 = (3182913384506505195334144089765267877469038441877635040176729603626336668768 : Int) * 15513378423553810750680933500416211857275157912295875317010526740568245894465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G038082P01LogY ^ 2) * q11EdgeS004G038082P01LogH3)) = q11EdgeS004G038082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082P01LogY ^ 2) 2 3 q11EdgeS004G038082P01LogH3 q11EdgeS004G038082P01LogH2 q11EdgeS004G038082P01LogH3_exact hBridge32
theorem q11EdgeS004G038082P01LogH1_exact : hsum (q11EdgeS004G038082P01LogY ^ 2) 1 5 = q11EdgeS004G038082P01LogH1 := by
  have hBridge1 : q11EdgeS004G038082P01LogY = N3.frac (-347449813665) (1851573441887) := rfl
  have hInt2 : (1851573441887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1851573441887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3428324210701271766120769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-347449813665 : Int) * (-347449813665 : Int) * (3428324210701271766120769 : Int) = (120721373015843220732225 : Int) * 1851573441887 * 1851573441887 := rfl
  have hBridge6 : (q11EdgeS004G038082P01LogY * q11EdgeS004G038082P01LogY) = N3.frac (120721373015843220732225) (3428324210701271766120769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P01LogY ^ 2) = (q11EdgeS004G038082P01LogY * q11EdgeS004G038082P01LogY) := pow_two q11EdgeS004G038082P01LogY
  have hBridge8 : (q11EdgeS004G038082P01LogY ^ 2) = N3.frac (120721373015843220732225) (3428324210701271766120769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P01LogH1 = N3.frac (10867525572228929484341422657678621241656134134376030546372457489820428145206059205973073084872917997) (31910934503544154751941878218922550977419947670634156875594687276117009430801615866109243998171186151) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082P01LogH2 = N3.frac (3182913384506505195334144089765267877469038441877635040176729603626336668768) (15513378423553810750680933500416211857275157912295875317010526740568245894465) := rfl
  have hInt19 : (3428324210701271766120769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15513378423553810750680933500416211857275157912295875317010526740568245894465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10636978167848051583980626072974183659139982556878052291864895758705669810267205288703081332723728717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120721373015843220732225 : Int) * (3182913384506505195334144089765267877469038441877635040176729603626336668768 : Int) * (10636978167848051583980626072974183659139982556878052291864895758705669810267205288703081332723728717 : Int) = (76849134793625966786932194901479194172050525832659418169187243704919444979617972423330584049729760 : Int) * 3428324210701271766120769 * 15513378423553810750680933500416211857275157912295875317010526740568245894465 := rfl
  have hBridge23 : ((q11EdgeS004G038082P01LogY ^ 2) * q11EdgeS004G038082P01LogH2) = N3.frac (76849134793625966786932194901479194172050525832659418169187243704919444979617972423330584049729760) (10636978167848051583980626072974183659139982556878052291864895758705669810267205288703081332723728717) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10636978167848051583980626072974183659139982556878052291864895758705669810267205288703081332723728717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31910934503544154751941878218922550977419947670634156875594687276117009430801615866109243998171186151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10636978167848051583980626072974183659139982556878052291864895758705669810267205288703081332723728717 + (76849134793625966786932194901479194172050525832659418169187243704919444979617972423330584049729760 : Int) * 3) * (31910934503544154751941878218922550977419947670634156875594687276117009430801615866109243998171186151 : Int) = (10867525572228929484341422657678621241656134134376030546372457489820428145206059205973073084872917997 : Int) * 3 * 10636978167848051583980626072974183659139982556878052291864895758705669810267205288703081332723728717 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G038082P01LogY ^ 2) * q11EdgeS004G038082P01LogH2)) = N3.frac (10867525572228929484341422657678621241656134134376030546372457489820428145206059205973073084872917997) (31910934503544154751941878218922550977419947670634156875594687276117009430801615866109243998171186151) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31910934503544154751941878218922550977419947670634156875594687276117009430801615866109243998171186151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31910934503544154751941878218922550977419947670634156875594687276117009430801615866109243998171186151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10867525572228929484341422657678621241656134134376030546372457489820428145206059205973073084872917997 : Int) * 31910934503544154751941878218922550977419947670634156875594687276117009430801615866109243998171186151 = (10867525572228929484341422657678621241656134134376030546372457489820428145206059205973073084872917997 : Int) * 31910934503544154751941878218922550977419947670634156875594687276117009430801615866109243998171186151 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G038082P01LogY ^ 2) * q11EdgeS004G038082P01LogH2)) = q11EdgeS004G038082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082P01LogY ^ 2) 1 4 q11EdgeS004G038082P01LogH2 q11EdgeS004G038082P01LogH1 q11EdgeS004G038082P01LogH2_exact hBridge32
theorem q11EdgeS004G038082P01LogH0_exact : hsum (q11EdgeS004G038082P01LogY ^ 2) 0 6 = q11EdgeS004G038082P01LogH0 := by
  have hBridge1 : q11EdgeS004G038082P01LogY = N3.frac (-347449813665) (1851573441887) := rfl
  have hInt2 : (1851573441887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1851573441887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3428324210701271766120769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-347449813665 : Int) * (-347449813665 : Int) * (3428324210701271766120769 : Int) = (120721373015843220732225 : Int) * 1851573441887 * 1851573441887 := rfl
  have hBridge6 : (q11EdgeS004G038082P01LogY * q11EdgeS004G038082P01LogY) = N3.frac (120721373015843220732225) (3428324210701271766120769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P01LogY ^ 2) = (q11EdgeS004G038082P01LogY * q11EdgeS004G038082P01LogY) := pow_two q11EdgeS004G038082P01LogY
  have hBridge8 : (q11EdgeS004G038082P01LogY ^ 2) = N3.frac (120721373015843220732225) (3428324210701271766120769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P01LogH0 = N3.frac (36904323984322419194019093732684155426338723055223519032368190265722228994790354439691844164515990081371391704427050455541148) (36467009781534331312644493307244652841341996855983185485048151909465014454154832998242906256585334213315523826947216215423373) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082P01LogH1 = N3.frac (10867525572228929484341422657678621241656134134376030546372457489820428145206059205973073084872917997) (31910934503544154751941878218922550977419947670634156875594687276117009430801615866109243998171186151) := rfl
  have hInt19 : (3428324210701271766120769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31910934503544154751941878218922550977419947670634156875594687276117009430801615866109243998171186151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36467009781534331312644493307244652841341996855983185485048151909465014454154832998242906256585334213315523826947216215423373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120721373015843220732225 : Int) * (10867525572228929484341422657678621241656134134376030546372457489820428145206059205973073084872917997 : Int) * (36467009781534331312644493307244652841341996855983185485048151909465014454154832998242906256585334213315523826947216215423373 : Int) = (437314202788087881374600425439502584996726199240333547320038356257214540635521441448937907930655868055867877479834240117775 : Int) * 3428324210701271766120769 * 31910934503544154751941878218922550977419947670634156875594687276117009430801615866109243998171186151 := rfl
  have hBridge23 : ((q11EdgeS004G038082P01LogY ^ 2) * q11EdgeS004G038082P01LogH1) = N3.frac (437314202788087881374600425439502584996726199240333547320038356257214540635521441448937907930655868055867877479834240117775) (36467009781534331312644493307244652841341996855983185485048151909465014454154832998242906256585334213315523826947216215423373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36467009781534331312644493307244652841341996855983185485048151909465014454154832998242906256585334213315523826947216215423373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (36467009781534331312644493307244652841341996855983185485048151909465014454154832998242906256585334213315523826947216215423373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36467009781534331312644493307244652841341996855983185485048151909465014454154832998242906256585334213315523826947216215423373 + (437314202788087881374600425439502584996726199240333547320038356257214540635521441448937907930655868055867877479834240117775 : Int) * 1) * (36467009781534331312644493307244652841341996855983185485048151909465014454154832998242906256585334213315523826947216215423373 : Int) = (36904323984322419194019093732684155426338723055223519032368190265722228994790354439691844164515990081371391704427050455541148 : Int) * 1 * 36467009781534331312644493307244652841341996855983185485048151909465014454154832998242906256585334213315523826947216215423373 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G038082P01LogY ^ 2) * q11EdgeS004G038082P01LogH1)) = N3.frac (36904323984322419194019093732684155426338723055223519032368190265722228994790354439691844164515990081371391704427050455541148) (36467009781534331312644493307244652841341996855983185485048151909465014454154832998242906256585334213315523826947216215423373) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (36467009781534331312644493307244652841341996855983185485048151909465014454154832998242906256585334213315523826947216215423373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36467009781534331312644493307244652841341996855983185485048151909465014454154832998242906256585334213315523826947216215423373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (36904323984322419194019093732684155426338723055223519032368190265722228994790354439691844164515990081371391704427050455541148 : Int) * 36467009781534331312644493307244652841341996855983185485048151909465014454154832998242906256585334213315523826947216215423373 = (36904323984322419194019093732684155426338723055223519032368190265722228994790354439691844164515990081371391704427050455541148 : Int) * 36467009781534331312644493307244652841341996855983185485048151909465014454154832998242906256585334213315523826947216215423373 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G038082P01LogY ^ 2) * q11EdgeS004G038082P01LogH1)) = q11EdgeS004G038082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082P01LogY ^ 2) 0 5 q11EdgeS004G038082P01LogH1 q11EdgeS004G038082P01LogH0 q11EdgeS004G038082P01LogH1_exact hBridge32
theorem q11EdgeS004G038082P01LogP0_exact : (q11EdgeS004G038082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G038082P01LogP0 := by
  have hBridge1 : q11EdgeS004G038082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G038082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G038082P01LogP1_exact : (q11EdgeS004G038082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G038082P01LogP1 := by
  have hBridge1 : q11EdgeS004G038082P01LogP1 = N3.frac (120721373015843220732225) (3428324210701271766120769) := rfl
  have hBridge2 : q11EdgeS004G038082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G038082P01LogY = N3.frac (-347449813665) (1851573441887) := rfl
  have hInt4 : (1851573441887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1851573441887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3428324210701271766120769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-347449813665 : Int) * (-347449813665 : Int) * (3428324210701271766120769 : Int) = (120721373015843220732225 : Int) * 1851573441887 * 1851573441887 := rfl
  have hBridge8 : (q11EdgeS004G038082P01LogY * q11EdgeS004G038082P01LogY) = N3.frac (120721373015843220732225) (3428324210701271766120769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P01LogY ^ 2) = (q11EdgeS004G038082P01LogY * q11EdgeS004G038082P01LogY) := pow_two q11EdgeS004G038082P01LogY
  have hBridge10 : (q11EdgeS004G038082P01LogY ^ 2) = N3.frac (120721373015843220732225) (3428324210701271766120769) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3428324210701271766120769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3428324210701271766120769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (120721373015843220732225 : Int) * (3428324210701271766120769 : Int) = (120721373015843220732225 : Int) * 1 * 3428324210701271766120769 := rfl
  have hBridge15 : (q11EdgeS004G038082P01LogP0 * (q11EdgeS004G038082P01LogY ^ 2)) = N3.frac (120721373015843220732225) (3428324210701271766120769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3428324210701271766120769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3428324210701271766120769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (120721373015843220732225 : Int) * 3428324210701271766120769 = (120721373015843220732225 : Int) * 3428324210701271766120769 := rfl
  have hBridge19 : (q11EdgeS004G038082P01LogP0 * (q11EdgeS004G038082P01LogY ^ 2)) = q11EdgeS004G038082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P01LogY ^ 2) 0 q11EdgeS004G038082P01LogP0 q11EdgeS004G038082P01LogP1 q11EdgeS004G038082P01LogP0_exact hBridge19
theorem q11EdgeS004G038082P01LogP2_exact : (q11EdgeS004G038082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G038082P01LogP2 := by
  have hBridge1 : q11EdgeS004G038082P01LogP2 = N3.frac (14573649902830359719323542333020004065153450625) (11753406893680498047654362382993122535830693151361) := rfl
  have hBridge2 : q11EdgeS004G038082P01LogP1 = N3.frac (120721373015843220732225) (3428324210701271766120769) := rfl
  have hBridge3 : q11EdgeS004G038082P01LogY = N3.frac (-347449813665) (1851573441887) := rfl
  have hInt4 : (1851573441887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1851573441887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3428324210701271766120769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-347449813665 : Int) * (-347449813665 : Int) * (3428324210701271766120769 : Int) = (120721373015843220732225 : Int) * 1851573441887 * 1851573441887 := rfl
  have hBridge8 : (q11EdgeS004G038082P01LogY * q11EdgeS004G038082P01LogY) = N3.frac (120721373015843220732225) (3428324210701271766120769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P01LogY ^ 2) = (q11EdgeS004G038082P01LogY * q11EdgeS004G038082P01LogY) := pow_two q11EdgeS004G038082P01LogY
  have hBridge10 : (q11EdgeS004G038082P01LogY ^ 2) = N3.frac (120721373015843220732225) (3428324210701271766120769) := hBridge9.trans hBridge8
  have hInt11 : (3428324210701271766120769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3428324210701271766120769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11753406893680498047654362382993122535830693151361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (120721373015843220732225 : Int) * (120721373015843220732225 : Int) * (11753406893680498047654362382993122535830693151361 : Int) = (14573649902830359719323542333020004065153450625 : Int) * 3428324210701271766120769 * 3428324210701271766120769 := rfl
  have hBridge15 : (q11EdgeS004G038082P01LogP1 * (q11EdgeS004G038082P01LogY ^ 2)) = N3.frac (14573649902830359719323542333020004065153450625) (11753406893680498047654362382993122535830693151361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11753406893680498047654362382993122535830693151361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11753406893680498047654362382993122535830693151361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14573649902830359719323542333020004065153450625 : Int) * 11753406893680498047654362382993122535830693151361 = (14573649902830359719323542333020004065153450625 : Int) * 11753406893680498047654362382993122535830693151361 := rfl
  have hBridge19 : (q11EdgeS004G038082P01LogP1 * (q11EdgeS004G038082P01LogY ^ 2)) = q11EdgeS004G038082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P01LogY ^ 2) 1 q11EdgeS004G038082P01LogP1 q11EdgeS004G038082P01LogP2 q11EdgeS004G038082P01LogP1_exact hBridge19
theorem q11EdgeS004G038082P01LogP3_exact : (q11EdgeS004G038082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G038082P01LogP3 := by
  have hBridge1 : q11EdgeS004G038082P01LogP3 = N3.frac (1759351026121891163685343473478139405053935988738401053617997883890625) (40294489411828079871898528572509641187727682889080195628598770754722716609) := rfl
  have hBridge2 : q11EdgeS004G038082P01LogP2 = N3.frac (14573649902830359719323542333020004065153450625) (11753406893680498047654362382993122535830693151361) := rfl
  have hBridge3 : q11EdgeS004G038082P01LogY = N3.frac (-347449813665) (1851573441887) := rfl
  have hInt4 : (1851573441887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1851573441887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3428324210701271766120769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-347449813665 : Int) * (-347449813665 : Int) * (3428324210701271766120769 : Int) = (120721373015843220732225 : Int) * 1851573441887 * 1851573441887 := rfl
  have hBridge8 : (q11EdgeS004G038082P01LogY * q11EdgeS004G038082P01LogY) = N3.frac (120721373015843220732225) (3428324210701271766120769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P01LogY ^ 2) = (q11EdgeS004G038082P01LogY * q11EdgeS004G038082P01LogY) := pow_two q11EdgeS004G038082P01LogY
  have hBridge10 : (q11EdgeS004G038082P01LogY ^ 2) = N3.frac (120721373015843220732225) (3428324210701271766120769) := hBridge9.trans hBridge8
  have hInt11 : (11753406893680498047654362382993122535830693151361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3428324210701271766120769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40294489411828079871898528572509641187727682889080195628598770754722716609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14573649902830359719323542333020004065153450625 : Int) * (120721373015843220732225 : Int) * (40294489411828079871898528572509641187727682889080195628598770754722716609 : Int) = (1759351026121891163685343473478139405053935988738401053617997883890625 : Int) * 11753406893680498047654362382993122535830693151361 * 3428324210701271766120769 := rfl
  have hBridge15 : (q11EdgeS004G038082P01LogP2 * (q11EdgeS004G038082P01LogY ^ 2)) = N3.frac (1759351026121891163685343473478139405053935988738401053617997883890625) (40294489411828079871898528572509641187727682889080195628598770754722716609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40294489411828079871898528572509641187727682889080195628598770754722716609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40294489411828079871898528572509641187727682889080195628598770754722716609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1759351026121891163685343473478139405053935988738401053617997883890625 : Int) * 40294489411828079871898528572509641187727682889080195628598770754722716609 = (1759351026121891163685343473478139405053935988738401053617997883890625 : Int) * 40294489411828079871898528572509641187727682889080195628598770754722716609 := rfl
  have hBridge19 : (q11EdgeS004G038082P01LogP2 * (q11EdgeS004G038082P01LogY ^ 2)) = q11EdgeS004G038082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P01LogY ^ 2) 2 q11EdgeS004G038082P01LogP2 q11EdgeS004G038082P01LogP3 q11EdgeS004G038082P01LogP2_exact hBridge19
theorem q11EdgeS004G038082P01LogP4_exact : (q11EdgeS004G038082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G038082P01LogP4 := by
  have hBridge1 : q11EdgeS004G038082P01LogP4 = N3.frac (212391271490267353288978077719294739218893244267081558618529611749048279747577128344312890625) (138142573608416254337410728220443943625194578660753925868375269593580127406067601151988069256152321) := rfl
  have hBridge2 : q11EdgeS004G038082P01LogP3 = N3.frac (1759351026121891163685343473478139405053935988738401053617997883890625) (40294489411828079871898528572509641187727682889080195628598770754722716609) := rfl
  have hBridge3 : q11EdgeS004G038082P01LogY = N3.frac (-347449813665) (1851573441887) := rfl
  have hInt4 : (1851573441887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1851573441887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3428324210701271766120769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-347449813665 : Int) * (-347449813665 : Int) * (3428324210701271766120769 : Int) = (120721373015843220732225 : Int) * 1851573441887 * 1851573441887 := rfl
  have hBridge8 : (q11EdgeS004G038082P01LogY * q11EdgeS004G038082P01LogY) = N3.frac (120721373015843220732225) (3428324210701271766120769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P01LogY ^ 2) = (q11EdgeS004G038082P01LogY * q11EdgeS004G038082P01LogY) := pow_two q11EdgeS004G038082P01LogY
  have hBridge10 : (q11EdgeS004G038082P01LogY ^ 2) = N3.frac (120721373015843220732225) (3428324210701271766120769) := hBridge9.trans hBridge8
  have hInt11 : (40294489411828079871898528572509641187727682889080195628598770754722716609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3428324210701271766120769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (138142573608416254337410728220443943625194578660753925868375269593580127406067601151988069256152321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1759351026121891163685343473478139405053935988738401053617997883890625 : Int) * (120721373015843220732225 : Int) * (138142573608416254337410728220443943625194578660753925868375269593580127406067601151988069256152321 : Int) = (212391271490267353288978077719294739218893244267081558618529611749048279747577128344312890625 : Int) * 40294489411828079871898528572509641187727682889080195628598770754722716609 * 3428324210701271766120769 := rfl
  have hBridge15 : (q11EdgeS004G038082P01LogP3 * (q11EdgeS004G038082P01LogY ^ 2)) = N3.frac (212391271490267353288978077719294739218893244267081558618529611749048279747577128344312890625) (138142573608416254337410728220443943625194578660753925868375269593580127406067601151988069256152321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (138142573608416254337410728220443943625194578660753925868375269593580127406067601151988069256152321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (138142573608416254337410728220443943625194578660753925868375269593580127406067601151988069256152321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (212391271490267353288978077719294739218893244267081558618529611749048279747577128344312890625 : Int) * 138142573608416254337410728220443943625194578660753925868375269593580127406067601151988069256152321 = (212391271490267353288978077719294739218893244267081558618529611749048279747577128344312890625 : Int) * 138142573608416254337410728220443943625194578660753925868375269593580127406067601151988069256152321 := rfl
  have hBridge19 : (q11EdgeS004G038082P01LogP3 * (q11EdgeS004G038082P01LogY ^ 2)) = q11EdgeS004G038082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P01LogY ^ 2) 3 q11EdgeS004G038082P01LogP3 q11EdgeS004G038082P01LogP4 q11EdgeS004G038082P01LogP3_exact hBridge19
theorem q11EdgeS004G038082P01LogP5_exact : (q11EdgeS004G038082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G038082P01LogP5 := by
  have hBridge1 : q11EdgeS004G038082P01LogP5 = N3.frac (25640165910885792821939731613109985532687597744644608709400095646102094749323206006731954447345675801922318837890625) (473597529630315991073305107886294192744701257869911499805820154668376811092919909068089691643965379393708101648665145654849) := rfl
  have hBridge2 : q11EdgeS004G038082P01LogP4 = N3.frac (212391271490267353288978077719294739218893244267081558618529611749048279747577128344312890625) (138142573608416254337410728220443943625194578660753925868375269593580127406067601151988069256152321) := rfl
  have hBridge3 : q11EdgeS004G038082P01LogY = N3.frac (-347449813665) (1851573441887) := rfl
  have hInt4 : (1851573441887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1851573441887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3428324210701271766120769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-347449813665 : Int) * (-347449813665 : Int) * (3428324210701271766120769 : Int) = (120721373015843220732225 : Int) * 1851573441887 * 1851573441887 := rfl
  have hBridge8 : (q11EdgeS004G038082P01LogY * q11EdgeS004G038082P01LogY) = N3.frac (120721373015843220732225) (3428324210701271766120769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P01LogY ^ 2) = (q11EdgeS004G038082P01LogY * q11EdgeS004G038082P01LogY) := pow_two q11EdgeS004G038082P01LogY
  have hBridge10 : (q11EdgeS004G038082P01LogY ^ 2) = N3.frac (120721373015843220732225) (3428324210701271766120769) := hBridge9.trans hBridge8
  have hInt11 : (138142573608416254337410728220443943625194578660753925868375269593580127406067601151988069256152321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3428324210701271766120769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (473597529630315991073305107886294192744701257869911499805820154668376811092919909068089691643965379393708101648665145654849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (212391271490267353288978077719294739218893244267081558618529611749048279747577128344312890625 : Int) * (120721373015843220732225 : Int) * (473597529630315991073305107886294192744701257869911499805820154668376811092919909068089691643965379393708101648665145654849 : Int) = (25640165910885792821939731613109985532687597744644608709400095646102094749323206006731954447345675801922318837890625 : Int) * 138142573608416254337410728220443943625194578660753925868375269593580127406067601151988069256152321 * 3428324210701271766120769 := rfl
  have hBridge15 : (q11EdgeS004G038082P01LogP4 * (q11EdgeS004G038082P01LogY ^ 2)) = N3.frac (25640165910885792821939731613109985532687597744644608709400095646102094749323206006731954447345675801922318837890625) (473597529630315991073305107886294192744701257869911499805820154668376811092919909068089691643965379393708101648665145654849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (473597529630315991073305107886294192744701257869911499805820154668376811092919909068089691643965379393708101648665145654849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (473597529630315991073305107886294192744701257869911499805820154668376811092919909068089691643965379393708101648665145654849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25640165910885792821939731613109985532687597744644608709400095646102094749323206006731954447345675801922318837890625 : Int) * 473597529630315991073305107886294192744701257869911499805820154668376811092919909068089691643965379393708101648665145654849 = (25640165910885792821939731613109985532687597744644608709400095646102094749323206006731954447345675801922318837890625 : Int) * 473597529630315991073305107886294192744701257869911499805820154668376811092919909068089691643965379393708101648665145654849 := rfl
  have hBridge19 : (q11EdgeS004G038082P01LogP4 * (q11EdgeS004G038082P01LogY ^ 2)) = q11EdgeS004G038082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P01LogY ^ 2) 4 q11EdgeS004G038082P01LogP4 q11EdgeS004G038082P01LogP5 q11EdgeS004G038082P01LogP4_exact hBridge19
theorem q11EdgeS004G038082P01LogP6_exact : (q11EdgeS004G038082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G038082P01LogP6 := by
  have hBridge1 : q11EdgeS004G038082P01LogP6 = N3.frac (3095316033116151363795143418236903897248459545205846519458622168898107371897110913936007515550186542039519672440139858149540418886962890625) (1623645876959925238181040708337184848559239711888811526954142597099768241735188728776855962142060727381087775375695377667360782558320825668924458881) := rfl
  have hBridge2 : q11EdgeS004G038082P01LogP5 = N3.frac (25640165910885792821939731613109985532687597744644608709400095646102094749323206006731954447345675801922318837890625) (473597529630315991073305107886294192744701257869911499805820154668376811092919909068089691643965379393708101648665145654849) := rfl
  have hBridge3 : q11EdgeS004G038082P01LogY = N3.frac (-347449813665) (1851573441887) := rfl
  have hInt4 : (1851573441887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1851573441887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3428324210701271766120769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-347449813665 : Int) * (-347449813665 : Int) * (3428324210701271766120769 : Int) = (120721373015843220732225 : Int) * 1851573441887 * 1851573441887 := rfl
  have hBridge8 : (q11EdgeS004G038082P01LogY * q11EdgeS004G038082P01LogY) = N3.frac (120721373015843220732225) (3428324210701271766120769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P01LogY ^ 2) = (q11EdgeS004G038082P01LogY * q11EdgeS004G038082P01LogY) := pow_two q11EdgeS004G038082P01LogY
  have hBridge10 : (q11EdgeS004G038082P01LogY ^ 2) = N3.frac (120721373015843220732225) (3428324210701271766120769) := hBridge9.trans hBridge8
  have hInt11 : (473597529630315991073305107886294192744701257869911499805820154668376811092919909068089691643965379393708101648665145654849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3428324210701271766120769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1623645876959925238181040708337184848559239711888811526954142597099768241735188728776855962142060727381087775375695377667360782558320825668924458881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25640165910885792821939731613109985532687597744644608709400095646102094749323206006731954447345675801922318837890625 : Int) * (120721373015843220732225 : Int) * (1623645876959925238181040708337184848559239711888811526954142597099768241735188728776855962142060727381087775375695377667360782558320825668924458881 : Int) = (3095316033116151363795143418236903897248459545205846519458622168898107371897110913936007515550186542039519672440139858149540418886962890625 : Int) * 473597529630315991073305107886294192744701257869911499805820154668376811092919909068089691643965379393708101648665145654849 * 3428324210701271766120769 := rfl
  have hBridge15 : (q11EdgeS004G038082P01LogP5 * (q11EdgeS004G038082P01LogY ^ 2)) = N3.frac (3095316033116151363795143418236903897248459545205846519458622168898107371897110913936007515550186542039519672440139858149540418886962890625) (1623645876959925238181040708337184848559239711888811526954142597099768241735188728776855962142060727381087775375695377667360782558320825668924458881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1623645876959925238181040708337184848559239711888811526954142597099768241735188728776855962142060727381087775375695377667360782558320825668924458881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1623645876959925238181040708337184848559239711888811526954142597099768241735188728776855962142060727381087775375695377667360782558320825668924458881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3095316033116151363795143418236903897248459545205846519458622168898107371897110913936007515550186542039519672440139858149540418886962890625 : Int) * 1623645876959925238181040708337184848559239711888811526954142597099768241735188728776855962142060727381087775375695377667360782558320825668924458881 = (3095316033116151363795143418236903897248459545205846519458622168898107371897110913936007515550186542039519672440139858149540418886962890625 : Int) * 1623645876959925238181040708337184848559239711888811526954142597099768241735188728776855962142060727381087775375695377667360782558320825668924458881 := rfl
  have hBridge19 : (q11EdgeS004G038082P01LogP5 * (q11EdgeS004G038082P01LogY ^ 2)) = q11EdgeS004G038082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P01LogY ^ 2) 5 q11EdgeS004G038082P01LogP5 q11EdgeS004G038082P01LogP6 q11EdgeS004G038082P01LogP5_exact hBridge19
def q11EdgeS004G038082P01LogPositive : QI := ⟨((553324551099 : Rat) / 549755813888), ((1106649103831 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G038082P01LogPositive_exact : logPos q11EdgeS004G038082P01LogArgument q11EdgeS004G038082P01LogK = q11EdgeS004G038082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G038082P01LogArgument q11EdgeS004G038082P01LogK q11EdgeS004G038082P01LogDown q11EdgeS004G038082P01LogUp q11EdgeS004G038082P01LogY q11EdgeS004G038082P01LogH0 q11EdgeS004G038082P01LogP6 q11EdgeS004G038082P01LogPositive
    q11EdgeS004G038082P01LogDown_exact q11EdgeS004G038082P01LogUp_exact q11EdgeS004G038082P01LogY_exact q11EdgeS004G038082P01LogH0_exact q11EdgeS004G038082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082P01LogDown = N3.frac (752061814111) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G038082P01LogUp = N3.frac (23501931691) (34359738368) := rfl
  have hBridge6 : q11EdgeS004G038082P01LogY = N3.frac (-347449813665) (1851573441887) := rfl
  have hBridge7 : q11EdgeS004G038082P01LogH0 = N3.frac (36904323984322419194019093732684155426338723055223519032368190265722228994790354439691844164515990081371391704427050455541148) (36467009781534331312644493307244652841341996855983185485048151909465014454154832998242906256585334213315523826947216215423373) := rfl
  have hBridge8 : q11EdgeS004G038082P01LogP6 = N3.frac (3095316033116151363795143418236903897248459545205846519458622168898107371897110913936007515550186542039519672440139858149540418886962890625) (1623645876959925238181040708337184848559239711888811526954142597099768241735188728776855962142060727381087775375695377667360782558320825668924458881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (752061814111 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 752061814110 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G038082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1851573441887 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1851573441886 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-347449813665 : Int) * 1 < (0 : Int) * 1851573441887 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 347449813664 rfl
  have hBridge16 : q11EdgeS004G038082P01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G038082P01LogY) = N3.frac (347449813665) (1851573441887) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-347449813665) (1851573441887))
  have hInt18 : (1851573441887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (36467009781534331312644493307244652841341996855983185485048151909465014454154832998242906256585334213315523826947216215423373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (67521346816522417764408163156912117653820035246714319397948946206936568025689668702172301760787594029074843918189015287864632800517024851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-347449813665 : Int) * (36904323984322419194019093732684155426338723055223519032368190265722228994790354439691844164515990081371391704427050455541148 : Int) * (67521346816522417764408163156912117653820035246714319397948946206936568025689668702172301760787594029074843918189015287864632800517024851 : Int) = (-12822400491785614930243953599873279123179287958711451192721908811498455300888368905810236734981298358685478235364905436363325239340187420 : Int) * 1851573441887 * 36467009781534331312644493307244652841341996855983185485048151909465014454154832998242906256585334213315523826947216215423373 := rfl
  have hBridge22 : (q11EdgeS004G038082P01LogY * q11EdgeS004G038082P01LogH0) = N3.frac (-12822400491785614930243953599873279123179287958711451192721908811498455300888368905810236734981298358685478235364905436363325239340187420) (67521346816522417764408163156912117653820035246714319397948946206936568025689668702172301760787594029074843918189015287864632800517024851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (67521346816522417764408163156912117653820035246714319397948946206936568025689668702172301760787594029074843918189015287864632800517024851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (67521346816522417764408163156912117653820035246714319397948946206936568025689668702172301760787594029074843918189015287864632800517024851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-12822400491785614930243953599873279123179287958711451192721908811498455300888368905810236734981298358685478235364905436363325239340187420 : Int) * (67521346816522417764408163156912117653820035246714319397948946206936568025689668702172301760787594029074843918189015287864632800517024851 : Int) = (-25644800983571229860487907199746558246358575917422902385443817622996910601776737811620473469962596717370956470729810872726650478680374840 : Int) * 1 * 67521346816522417764408163156912117653820035246714319397948946206936568025689668702172301760787594029074843918189015287864632800517024851 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G038082P01LogY * q11EdgeS004G038082P01LogH0)) = N3.frac (-25644800983571229860487907199746558246358575917422902385443817622996910601776737811620473469962596717370956470729810872726650478680374840) (67521346816522417764408163156912117653820035246714319397948946206936568025689668702172301760787594029074843918189015287864632800517024851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1851573441887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1623645876959925238181040708337184848559239711888811526954142597099768241735188728776855962142060727381087775375695377667360782558320825668924458881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3006299584808325285225067811563541846594978326357860992808321882125018987279637635744891317409812350247971475762436214953591557540911888495002159467692174548447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (347449813665 : Int) * (3095316033116151363795143418236903897248459545205846519458622168898107371897110913936007515550186542039519672440139858149540418886962890625 : Int) * (3006299584808325285225067811563541846594978326357860992808321882125018987279637635744891317409812350247971475762436214953591557540911888495002159467692174548447 : Int) = (1075466978940493760652558207898363421925489575190062017254487069261285564736814044598903663011951903987621799255428429580597350247661303045426025390625 : Int) * 1851573441887 * 1623645876959925238181040708337184848559239711888811526954142597099768241735188728776855962142060727381087775375695377667360782558320825668924458881 := rfl
  have hBridge32 : ((-q11EdgeS004G038082P01LogY) * q11EdgeS004G038082P01LogP6) = N3.frac (1075466978940493760652558207898363421925489575190062017254487069261285564736814044598903663011951903987621799255428429580597350247661303045426025390625) (3006299584808325285225067811563541846594978326357860992808321882125018987279637635744891317409812350247971475762436214953591557540911888495002159467692174548447) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1851573441887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1851573441887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3428324210701271766120769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-347449813665 : Int) * (-347449813665 : Int) * (3428324210701271766120769 : Int) = (120721373015843220732225 : Int) * 1851573441887 * 1851573441887 := rfl
  have hBridge37 : (q11EdgeS004G038082P01LogY * q11EdgeS004G038082P01LogY) = N3.frac (120721373015843220732225) (3428324210701271766120769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G038082P01LogY ^ 2) = (q11EdgeS004G038082P01LogY * q11EdgeS004G038082P01LogY) := pow_two q11EdgeS004G038082P01LogY
  have hBridge39 : (q11EdgeS004G038082P01LogY ^ 2) = N3.frac (120721373015843220732225) (3428324210701271766120769) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3428324210701271766120769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3428324210701271766120769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3428324210701271766120769 - (120721373015843220732225 : Int) * 1) * (3428324210701271766120769 : Int) = (3307602837685428545388544 : Int) * 1 * 3428324210701271766120769 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G038082P01LogY ^ 2)) = N3.frac (3307602837685428545388544) (3428324210701271766120769) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3006299584808325285225067811563541846594978326357860992808321882125018987279637635744891317409812350247971475762436214953591557540911888495002159467692174548447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3428324210701271766120769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2900438939411318519516623312069879517637298926122574286517792600074345093245131339806041136283593599173852307452949295659177702104493644641465425521998164918272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3307602837685428545388544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1075466978940493760652558207898363421925489575190062017254487069261285564736814044598903663011951903987621799255428429580597350247661303045426025390625 : Int) * 3428324210701271766120769 * (2900438939411318519516623312069879517637298926122574286517792600074345093245131339806041136283593599173852307452949295659177702104493644641465425521998164918272 : Int) = (1075466978940493760652558207898363421925489575190062017254487069261285564736814044598903663011951903987621799255428429580597350247661303045426025390625 : Int) * 3006299584808325285225067811563541846594978326357860992808321882125018987279637635744891317409812350247971475762436214953591557540911888495002159467692174548447 * (3307602837685428545388544 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G038082P01LogY) * q11EdgeS004G038082P01LogP6) / ((1 : Rat) - (q11EdgeS004G038082P01LogY ^ 2))) = N3.frac (1075466978940493760652558207898363421925489575190062017254487069261285564736814044598903663011951903987621799255428429580597350247661303045426025390625) (2900438939411318519516623312069879517637298926122574286517792600074345093245131339806041136283593599173852307452949295659177702104493644641465425521998164918272) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2900438939411318519516623312069879517637298926122574286517792600074345093245131339806041136283593599173852307452949295659177702104493644641465425521998164918272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1450219469705659259758311656034939758818649463061287143258896300037172546622565669903020568141796799586926153726474647829588851052246822320732712760999082459136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1075466978940493760652558207898363421925489575190062017254487069261285564736814044598903663011951903987621799255428429580597350247661303045426025390625 : Int) * (1450219469705659259758311656034939758818649463061287143258896300037172546622565669903020568141796799586926153726474647829588851052246822320732712760999082459136 : Int) = (1075466978940493760652558207898363421925489575190062017254487069261285564736814044598903663011951903987621799255428429580597350247661303045426025390625 : Int) * 1 * 2900438939411318519516623312069879517637298926122574286517792600074345093245131339806041136283593599173852307452949295659177702104493644641465425521998164918272 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G038082P01LogY) * q11EdgeS004G038082P01LogP6) / ((1 : Rat) - (q11EdgeS004G038082P01LogY ^ 2)))) = N3.frac (1075466978940493760652558207898363421925489575190062017254487069261285564736814044598903663011951903987621799255428429580597350247661303045426025390625) (1450219469705659259758311656034939758818649463061287143258896300037172546622565669903020568141796799586926153726474647829588851052246822320732712760999082459136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G038082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G038082P01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G038082P01LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G038082P01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((23501931691 : Int) * 1099511627776 - (752061814111 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G038082P01LogUp - q11EdgeS004G038082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (752061814111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (752061814111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (752061814111 : Int) = (1 : Int) * 1099511627776 * (752061814111 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G038082P01LogUp - q11EdgeS004G038082P01LogDown) / q11EdgeS004G038082P01LogDown) = N3.frac (1) (752061814111) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (67521346816522417764408163156912117653820035246714319397948946206936568025689668702172301760787594029074843918189015287864632800517024851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1450219469705659259758311656034939758818649463061287143258896300037172546622565669903020568141796799586926153726474647829588851052246822320732712760999082459136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (111666899167335763001389997514690361429036008655719110030935015102862286089937556582532583746918353568193313836938547882878341531023005318696418882596929349353472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-25644800983571229860487907199746558246358575917422902385443817622996910601776737811620473469962596717370956470729810872726650478680374840 : Int) * 1450219469705659259758311656034939758818649463061287143258896300037172546622565669903020568141796799586926153726474647829588851052246822320732712760999082459136 - (1075466978940493760652558207898363421925489575190062017254487069261285564736814044598903663011951903987621799255428429580597350247661303045426025390625 : Int) * 67521346816522417764408163156912117653820035246714319397948946206936568025689668702172301760787594029074843918189015287864632800517024851) * (111666899167335763001389997514690361429036008655719110030935015102862286089937556582532583746918353568193313836938547882878341531023005318696418882596929349353472 : Int) = (-42411408335380091834956442869531942454960029401425450602380977992058567945968052921785513965342464664554742567202842543192471734892029815602704139609901635994605 : Int) * 67521346816522417764408163156912117653820035246714319397948946206936568025689668702172301760787594029074843918189015287864632800517024851 * 1450219469705659259758311656034939758818649463061287143258896300037172546622565669903020568141796799586926153726474647829588851052246822320732712760999082459136 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G038082P01LogY * q11EdgeS004G038082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G038082P01LogY) * q11EdgeS004G038082P01LogP6) / ((1 : Rat) - (q11EdgeS004G038082P01LogY ^ 2))))) = N3.frac (-42411408335380091834956442869531942454960029401425450602380977992058567945968052921785513965342464664554742567202842543192471734892029815602704139609901635994605) (111666899167335763001389997514690361429036008655719110030935015102862286089937556582532583746918353568193313836938547882878341531023005318696418882596929349353472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G038082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (111666899167335763001389997514690361429036008655719110030935015102862286089937556582532583746918353568193313836938547882878341531023005318696418882596929349353472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (53246926864307290554709433324189358438985828712329440131633288909369605107277658740297595857104470047089249533147119466246767774116041812275132600115265536000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-42411408335380091834956442869531942454960029401425450602380977992058567945968052921785513965342464664554742567202842543192471734892029815602704139609901635994605 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 111666899167335763001389997514690361429036008655719110030935015102862286089937556582532583746918353568193313836938547882878341531023005318696418882596929349353472) * (53246926864307290554709433324189358438985828712329440131633288909369605107277658740297595857104470047089249533147119466246767774116041812275132600115265536000000000000000000000 : Int) = (53592579032917444921469073196498645906151981592925736278174549845398802787972648742056084547456942403232025724702572014628409887459227532515096828926625064346189919497278564399 : Int) * 111666899167335763001389997514690361429036008655719110030935015102862286089937556582532583746918353568193313836938547882878341531023005318696418882596929349353472 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G038082P01LogY * q11EdgeS004G038082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G038082P01LogY) * q11EdgeS004G038082P01LogP6) / ((1 : Rat) - (q11EdgeS004G038082P01LogY ^ 2))))) + ((q11EdgeS004G038082P01LogK : Rat) * L2.lo)) = N3.frac (53592579032917444921469073196498645906151981592925736278174549845398802787972648742056084547456942403232025724702572014628409887459227532515096828926625064346189919497278564399) (53246926864307290554709433324189358438985828712329440131633288909369605107277658740297595857104470047089249533147119466246767774116041812275132600115265536000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (67521346816522417764408163156912117653820035246714319397948946206936568025689668702172301760787594029074843918189015287864632800517024851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1450219469705659259758311656034939758818649463061287143258896300037172546622565669903020568141796799586926153726474647829588851052246822320732712760999082459136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (111666899167335763001389997514690361429036008655719110030935015102862286089937556582532583746918353568193313836938547882878341531023005318696418882596929349353472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-25644800983571229860487907199746558246358575917422902385443817622996910601776737811620473469962596717370956470729810872726650478680374840 : Int) * 1450219469705659259758311656034939758818649463061287143258896300037172546622565669903020568141796799586926153726474647829588851052246822320732712760999082459136 + (1075466978940493760652558207898363421925489575190062017254487069261285564736814044598903663011951903987621799255428429580597350247661303045426025390625 : Int) * 67521346816522417764408163156912117653820035246714319397948946206936568025689668702172301760787594029074843918189015287864632800517024851) * (111666899167335763001389997514690361429036008655719110030935015102862286089937556582532583746918353568193313836938547882878341531023005318696418882596929349353472 : Int) = (-42411408169758177078120403729037978438612062424900056023111427334867559279730075952316151097111300560714149353109085457856493579480037877462863470614293725838355 : Int) * 67521346816522417764408163156912117653820035246714319397948946206936568025689668702172301760787594029074843918189015287864632800517024851 * 1450219469705659259758311656034939758818649463061287143258896300037172546622565669903020568141796799586926153726474647829588851052246822320732712760999082459136 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G038082P01LogY * q11EdgeS004G038082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G038082P01LogY) * q11EdgeS004G038082P01LogP6) / ((1 : Rat) - (q11EdgeS004G038082P01LogY ^ 2))))) = N3.frac (-42411408169758177078120403729037978438612062424900056023111427334867559279730075952316151097111300560714149353109085457856493579480037877462863470614293725838355) (111666899167335763001389997514690361429036008655719110030935015102862286089937556582532583746918353568193313836938547882878341531023005318696418882596929349353472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (111666899167335763001389997514690361429036008655719110030935015102862286089937556582532583746918353568193313836938547882878341531023005318696418882596929349353472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (752061814111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (111666899167335763001389997514690361429036008655719110030935015102862286089937556582532583746918353568193313836938547882878341531023005318696418882596929349353472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-42411408169758177078120403729037978438612062424900056023111427334867559279730075952316151097111300560714149353109085457856493579480037877462863470614293725838355 : Int) * 752061814111 + (1 : Int) * 111666899167335763001389997514690361429036008655719110030935015102862286089937556582532583746918353568193313836938547882878341531023005318696418882596929349353472) * (111666899167335763001389997514690361429036008655719110030935015102862286089937556582532583746918353568193313836938547882878341531023005318696418882596929349353472 : Int) = (-42411408169609696066224678930702499401912225158125394237074074224713785643410610578611541092671797303001700876151695978040851303533632694203589479637646418115603 : Int) * 111666899167335763001389997514690361429036008655719110030935015102862286089937556582532583746918353568193313836938547882878341531023005318696418882596929349353472 * 752061814111 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G038082P01LogY * q11EdgeS004G038082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G038082P01LogY) * q11EdgeS004G038082P01LogP6) / ((1 : Rat) - (q11EdgeS004G038082P01LogY ^ 2))))) + ((q11EdgeS004G038082P01LogUp - q11EdgeS004G038082P01LogDown) / q11EdgeS004G038082P01LogDown)) = N3.frac (-42411408169609696066224678930702499401912225158125394237074074224713785643410610578611541092671797303001700876151695978040851303533632694203589479637646418115603) (111666899167335763001389997514690361429036008655719110030935015102862286089937556582532583746918353568193313836938547882878341531023005318696418882596929349353472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G038082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (111666899167335763001389997514690361429036008655719110030935015102862286089937556582532583746918353568193313836938547882878341531023005318696418882596929349353472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (53246926864307290554709433324189358438985828712329440131633288909369605107277658740297595857104470047089249533147119466246767774116041812275132600115265536000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-42411408169609696066224678930702499401912225158125394237074074224713785643410610578611541092671797303001700876151695978040851303533632694203589479637646418115603 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 111666899167335763001389997514690361429036008655719110030935015102862286089937556582532583746918353568193313836938547882878341531023005318696418882596929349353472) * (53246926864307290554709433324189358438985828712329440131633288909369605107277658740297595857104470047089249533147119466246767774116041812275132600115265536000000000000000000000 : Int) = (53592579111962929354144958271669217509474289293239989650445599242226605695258011163749742157802087855120161090448585308985713058155616834370599597936358850221698627385497376721 : Int) * 111666899167335763001389997514690361429036008655719110030935015102862286089937556582532583746918353568193313836938547882878341531023005318696418882596929349353472 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G038082P01LogY * q11EdgeS004G038082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G038082P01LogY) * q11EdgeS004G038082P01LogP6) / ((1 : Rat) - (q11EdgeS004G038082P01LogY ^ 2))))) + ((q11EdgeS004G038082P01LogUp - q11EdgeS004G038082P01LogDown) / q11EdgeS004G038082P01LogDown)) + ((q11EdgeS004G038082P01LogK : Rat) * L2.hi)) = N3.frac (53592579111962929354144958271669217509474289293239989650445599242226605695258011163749742157802087855120161090448585308985713058155616834370599597936358850221698627385497376721) (53246926864307290554709433324189358438985828712329440131633288909369605107277658740297595857104470047089249533147119466246767774116041812275132600115265536000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (53246926864307290554709433324189358438985828712329440131633288909369605107277658740297595857104470047089249533147119466246767774116041812275132600115265536000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1106649102198 : Int) * 53246926864307290554709433324189358438985828712329440131633288909369605107277658740297595857104470047089249533147119466246767774116041812275132600115265536000000000000000000000 ≤ (53592579032917444921469073196498645906151981592925736278174549845398802787972648742056084547456942403232025724702572014628409887459227532515096828926625064346189919497278564399 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8757288276165370548821471403721707541380366623025131446662715166797492490602171256956985545621188946780610486112117189911698483525733988409370636548771442095153944456933146624 rfl
  have hInt115 : (53592579032917444921469073196498645906151981592925736278174549845398802787972648742056084547456942403232025724702572014628409887459227532515096828926625064346189919497278564399 : Int) * 1099511627776 < ((1106649102198 : Int)+1) * 53246926864307290554709433324189358438985828712329440131633288909369605107277658740297595857104470047089249533147119466246767774116041812275132600115265536000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44489638588141920005887961920467650897605462089304308684970573742572112616675487483340610311483281100308639047035002276335069290590307823865761963566494093904846055543066853375 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G038082P01LogY * q11EdgeS004G038082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G038082P01LogY) * q11EdgeS004G038082P01LogP6) / ((1 : Rat) - (q11EdgeS004G038082P01LogY ^ 2))))) + ((q11EdgeS004G038082P01LogK : Rat) * L2.lo))) = N3.frac (1106649102198) 1099511627776 := root129_rdn_cert (1106649102198 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (53246926864307290554709433324189358438985828712329440131633288909369605107277658740297595857104470047089249533147119466246767774116041812275132600115265536000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1106649103831 : Int)-1) * 53246926864307290554709433324189358438985828712329440131633288909369605107277658740297595857104470047089249533147119466246767774116041812275132600115265536000000000000000000000 < (53592579111962929354144958271669217509474289293239989650445599242226605695258011163749742157802087855120161090448585308985713058155616834370599597936358850221698627385497376721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21201902640597467685325590747961444261771820181217660806975760438636003027957921057081759736132880749957562251347793241099675895081563052160689744839033392333111733884599402495 rfl
  have hInt119 : (53592579111962929354144958271669217509474289293239989650445599242226605695258011163749742157802087855120161090448585308985713058155616834370599597936358850221698627385497376721 : Int) * 1099511627776 ≤ (1106649103831 : Int) * 53246926864307290554709433324189358438985828712329440131633288909369605107277658740297595857104470047089249533147119466246767774116041812275132600115265536000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32045024223709822869383842576227914177214008531111779324657528470733602079319737683215836120971589297131687281799326225147091879034478760114442855276232143666888266115400597504 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G038082P01LogY * q11EdgeS004G038082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G038082P01LogY) * q11EdgeS004G038082P01LogP6) / ((1 : Rat) - (q11EdgeS004G038082P01LogY ^ 2))))) + ((q11EdgeS004G038082P01LogUp - q11EdgeS004G038082P01LogDown) / q11EdgeS004G038082P01LogDown)) + ((q11EdgeS004G038082P01LogK : Rat) * L2.hi))) = N3.frac (1106649103831) 1099511627776 := root129_rup_cert (1106649103831 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G038082P01LogPositive.lo = N3.frac (553324551099) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G038082P01LogPositive.hi = N3.frac (1106649103831) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1106649102198 : Int) * 549755813888 = (553324551099 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G038082P01LogY * q11EdgeS004G038082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G038082P01LogY) * q11EdgeS004G038082P01LogP6) / ((1 : Rat) - (q11EdgeS004G038082P01LogY ^ 2))))) + ((q11EdgeS004G038082P01LogK : Rat) * L2.lo))) = q11EdgeS004G038082P01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1106649103831 : Int) * 1099511627776 = (1106649103831 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G038082P01LogY * q11EdgeS004G038082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G038082P01LogY) * q11EdgeS004G038082P01LogP6) / ((1 : Rat) - (q11EdgeS004G038082P01LogY ^ 2))))) + ((q11EdgeS004G038082P01LogUp - q11EdgeS004G038082P01LogDown) / q11EdgeS004G038082P01LogDown)) + ((q11EdgeS004G038082P01LogK : Rat) * L2.hi))) = q11EdgeS004G038082P01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G038082P01LogValue : QI := ⟨((553324551099 : Rat) / 549755813888), ((1106649103831 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G038082P01LogValue_exact : logI q11EdgeS004G038082P01LogArgument = q11EdgeS004G038082P01LogValue := by
  refine q11LogI082_exact q11EdgeS004G038082P01LogArgument q11EdgeS004G038082P01LogK q11EdgeS004G038082P01LogPositive q11EdgeS004G038082P01LogValue q11EdgeS004G038082P01LogK_exact q11EdgeS004G038082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082P01LogArgument = N3.frac (54548615312920972708567218177654046509809) (19937469131617878332108415876583506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (19937469131617878332108415876583506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19937469131617878332108415876583506249999 rfl
  have hInt7 : (0 : Int) * 19937469131617878332108415876583506250000 < (54548615312920972708567218177654046509809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54548615312920972708567218177654046509808 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G038082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G038082P01LogPositive.lo = N3.frac (553324551099) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G038082P01LogPositive.hi = N3.frac (1106649103831) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G038082P01LogValue.lo = N3.frac (553324551099) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G038082P01LogValue.hi = N3.frac (1106649103831) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (553324551099 : Int) * 549755813888 = (553324551099 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G038082P01LogPositive.lo = q11EdgeS004G038082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1106649103831 : Int) * 1099511627776 = (1106649103831 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G038082P01LogPositive.hi = q11EdgeS004G038082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G038082P01AtanMagnitude : Rat := ((181501705821812603303 : Rat) / 146988931885000000000)
def q11EdgeS004G038082P01AtanReduced : Rat := ((146988931885000000000 : Rat) / 181501705821812603303)
def q11EdgeS004G038082P01AtanRatio : Rat := ((43450610074562190091 : Rat) / 1166973618942250413212)
def q11EdgeS004G038082P01AtanDown : Rat := ((20469379185 : Rat) / 549755813888)
def q11EdgeS004G038082P01AtanUp : Rat := ((40938758371 : Rat) / 1099511627776)
def q11EdgeS004G038082P01AtanIndex : Nat := 3
theorem q11EdgeS004G038082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G038082P01AtanArgument = q11EdgeS004G038082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G038082P01AtanArgument = N3.frac (181501705821812603303) (146988931885000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (146988931885000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 146988931884999999999 rfl
  have hInt5 : (0 : Int) * 146988931885000000000 ≤ (181501705821812603303 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 181501705821812603303 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G038082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G038082P01AtanMagnitude = N3.frac (181501705821812603303) (146988931885000000000) := rfl
  have hInt8 : (146988931885000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (146988931885000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (181501705821812603303 : Int) * 146988931885000000000 = (181501705821812603303 : Int) * 146988931885000000000 := rfl
  have hBridge11 : q11EdgeS004G038082P01AtanArgument = q11EdgeS004G038082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G038082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G038082P01AtanMagnitude = q11EdgeS004G038082P01AtanReduced := by
  have hBridge1 : q11EdgeS004G038082P01AtanMagnitude = N3.frac (181501705821812603303) (146988931885000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (146988931885000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 146988931884999999999 rfl
  have hInt5 : (1 : Int) * 146988931885000000000 < (181501705821812603303 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34512773936812603302 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G038082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (146988931885000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (181501705821812603303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (181501705821812603303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 146988931885000000000 * (181501705821812603303 : Int) = (146988931885000000000 : Int) * 1 * (181501705821812603303 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G038082P01AtanMagnitude) = N3.frac (146988931885000000000) (181501705821812603303) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G038082P01AtanReduced = N3.frac (146988931885000000000) (181501705821812603303) := rfl
  have hInt14 : (181501705821812603303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (181501705821812603303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (146988931885000000000 : Int) * 181501705821812603303 = (146988931885000000000 : Int) * 181501705821812603303 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G038082P01AtanMagnitude) = q11EdgeS004G038082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G038082P01AtanIndex_exact : atIdx q11EdgeS004G038082P01AtanReduced = q11EdgeS004G038082P01AtanIndex := by
  have hBridge1 : q11EdgeS004G038082P01AtanReduced = N3.frac (146988931885000000000) (181501705821812603303) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (181501705821812603303 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 181501705821812603302 rfl
  have hInt12 : (1 : Int) * 181501705821812603303 ≤ (146988931885000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 994409749258187396697 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G038082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (181501705821812603303 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 181501705821812603302 rfl
  have hInt24 : (3 : Int) * 181501705821812603303 ≤ (146988931885000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 631406337614562190091 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G038082P01AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (181501705821812603303 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 181501705821812603302 rfl
  have hInt36 : (5 : Int) * 181501705821812603303 ≤ (146988931885000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 268402925970936983485 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G038082P01AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G038082P01AtanIndex]
theorem q11EdgeS004G038082P01AtanRatio_exact : (q11EdgeS004G038082P01AtanReduced - (q11EdgeS004G038082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G038082P01AtanReduced * ((q11EdgeS004G038082P01AtanIndex : Rat) / 4)) = q11EdgeS004G038082P01AtanRatio := by
  have hBridge1 : q11EdgeS004G038082P01AtanReduced = N3.frac (146988931885000000000) (181501705821812603303) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G038082P01AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G038082P01AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G038082P01AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G038082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (181501705821812603303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (726006823287250413212 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((146988931885000000000 : Int) * 4 - (3 : Int) * 181501705821812603303) * (726006823287250413212 : Int) = (43450610074562190091 : Int) * 181501705821812603303 * 4 := rfl
  have hBridge16 : (q11EdgeS004G038082P01AtanReduced - ((q11EdgeS004G038082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (43450610074562190091) (726006823287250413212) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (181501705821812603303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (181501705821812603303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (146988931885000000000 : Int) * (3 : Int) * (181501705821812603303 : Int) = (110241698913750000000 : Int) * 181501705821812603303 * 4 := rfl
  have hBridge22 : (q11EdgeS004G038082P01AtanReduced * ((q11EdgeS004G038082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (110241698913750000000) (181501705821812603303) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (181501705821812603303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (181501705821812603303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 181501705821812603303 + (110241698913750000000 : Int) * 1) * (181501705821812603303 : Int) = (291743404735562603303 : Int) * 1 * 181501705821812603303 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G038082P01AtanReduced * ((q11EdgeS004G038082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (291743404735562603303) (181501705821812603303) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (726006823287250413212 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (181501705821812603303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1166973618942250413212 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (291743404735562603303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (43450610074562190091 : Int) * 181501705821812603303 * (1166973618942250413212 : Int) = (43450610074562190091 : Int) * 726006823287250413212 * (291743404735562603303 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G038082P01AtanReduced - ((q11EdgeS004G038082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G038082P01AtanReduced * ((q11EdgeS004G038082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (43450610074562190091) (1166973618942250413212) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G038082P01AtanRatio = N3.frac (43450610074562190091) (1166973618942250413212) := rfl
  have hInt35 : (1166973618942250413212 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1166973618942250413212 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (43450610074562190091 : Int) * 1166973618942250413212 = (43450610074562190091 : Int) * 1166973618942250413212 := rfl
  have hBridge38 : ((q11EdgeS004G038082P01AtanReduced - ((q11EdgeS004G038082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G038082P01AtanReduced * ((q11EdgeS004G038082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G038082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G038082P01AtanDown_exact : rdn q11EdgeS004G038082P01AtanRatio = q11EdgeS004G038082P01AtanDown := by
  have hBridge1 : q11EdgeS004G038082P01AtanRatio = N3.frac (43450610074562190091) (1166973618942250413212) := rfl
  have hInt2 : 0 < (1166973618942250413212 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (40938758370 : Int) * 1166973618942250413212 ≤ (43450610074562190091 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 900893706980223983176 rfl
  have hInt4 : (43450610074562190091 : Int) * 1099511627776 < ((40938758370 : Int)+1) * 1166973618942250413212 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 266079911962026430035 rfl
  have hBridge5 : (rdn q11EdgeS004G038082P01AtanRatio) = N3.frac (40938758370) 1099511627776 := root129_rdn_cert (40938758370 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G038082P01AtanDown = N3.frac (20469379185) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (40938758370 : Int) * 549755813888 = (20469379185 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G038082P01AtanRatio) = q11EdgeS004G038082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G038082P01AtanUp_exact : rup q11EdgeS004G038082P01AtanRatio = q11EdgeS004G038082P01AtanUp := by
  have hBridge1 : q11EdgeS004G038082P01AtanRatio = N3.frac (43450610074562190091) (1166973618942250413212) := rfl
  have hInt2 : 0 < (1166973618942250413212 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((40938758371 : Int)-1) * 1166973618942250413212 < (43450610074562190091 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 900893706980223983175 rfl
  have hInt4 : (43450610074562190091 : Int) * 1099511627776 ≤ (40938758371 : Int) * 1166973618942250413212 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 266079911962026430036 rfl
  have hBridge5 : (rup q11EdgeS004G038082P01AtanRatio) = N3.frac (40938758371) 1099511627776 := root129_rup_cert (40938758371 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G038082P01AtanUp = N3.frac (40938758371) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (40938758371 : Int) * 1099511627776 = (40938758371 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G038082P01AtanRatio) = q11EdgeS004G038082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G038082P01AtanH0 : Rat := ((194083431142662971406246018633302960921033797701492274651992240735559056415892699300991989431131469059720272290487760473 : Rat) / (77 * 2 ^ 390))
def q11EdgeS004G038082P01AtanH1 : Rat := ((641930974526407454135472856791911090278638590580926753278973904782813818986077910753584553055637 : Rat) / (231 * 2 ^ 312))
def q11EdgeS004G038082P01AtanH2 : Rat := ((2123635145589219603560522530702263238077379045105719992301510381708183293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS004G038082P01AtanH3 : Rat := ((1003700183638938308222278487610405003994374182471 : Rat) / (77 * 2 ^ 156))
def q11EdgeS004G038082P01AtanH4 : Rat := ((3320775044582256429063959 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G038082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G038082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G038082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G038082P01AtanP1 : Rat := ((418995484219311264225 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G038082P01AtanP2 : Rat := ((175557215796175114649308950415967764850625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G038082P01AtanP3 : Rat := ((73557680640712512451322998258294678400319539713738087031390625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G038082P01AtanP4 : Rat := ((30820336018104797194171575206041036312810310309578790123541632582324855228562890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G038082P01AtanP5 : Rat := ((12913581613707699119063626693688564693744055899343716720556021727221231937771754371677166372889150390625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G038082P01AtanP6 : Rat := ((5410732381241052336293388976735122677526898425079284717552402934506988220776390577024660196905903937072688275454121337890625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G038082P01AtanH6_exact : hsum (-q11EdgeS004G038082P01AtanDown ^ 2) 6 0 = q11EdgeS004G038082P01AtanH6 := by
  have hBridge1 : q11EdgeS004G038082P01AtanDown = N3.frac (20469379185) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20469379185 : Int) * (20469379185 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (418995484219311264225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G038082P01AtanDown * q11EdgeS004G038082P01AtanDown) = N3.frac (418995484219311264225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P01AtanDown ^ 2) = (q11EdgeS004G038082P01AtanDown * q11EdgeS004G038082P01AtanDown) := pow_two q11EdgeS004G038082P01AtanDown
  have hBridge8 : (q11EdgeS004G038082P01AtanDown ^ 2) = N3.frac (418995484219311264225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082P01AtanDown ^ 2)) = N3.frac (-418995484219311264225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (418995484219311264225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G038082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G038082P01AtanH5_exact : hsum (-q11EdgeS004G038082P01AtanDown ^ 2) 5 1 = q11EdgeS004G038082P01AtanH5 := by
  have hBridge1 : q11EdgeS004G038082P01AtanDown = N3.frac (20469379185) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20469379185 : Int) * (20469379185 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (418995484219311264225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G038082P01AtanDown * q11EdgeS004G038082P01AtanDown) = N3.frac (418995484219311264225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P01AtanDown ^ 2) = (q11EdgeS004G038082P01AtanDown * q11EdgeS004G038082P01AtanDown) := pow_two q11EdgeS004G038082P01AtanDown
  have hBridge8 : (q11EdgeS004G038082P01AtanDown ^ 2) = N3.frac (418995484219311264225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082P01AtanDown ^ 2)) = N3.frac (-418995484219311264225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (418995484219311264225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-418995484219311264225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G038082P01AtanDown ^ 2)) * q11EdgeS004G038082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G038082P01AtanDown ^ 2)) * q11EdgeS004G038082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G038082P01AtanDown ^ 2)) * q11EdgeS004G038082P01AtanH6)) = q11EdgeS004G038082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082P01AtanDown ^ 2) 5 0 q11EdgeS004G038082P01AtanH6 q11EdgeS004G038082P01AtanH5 q11EdgeS004G038082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_330fc714116725a6 : q11EdgeS004G038082P01AtanH4 = N3.frac (3320775044582256429063959) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G038082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P01AtanH4_exact : hsum (-q11EdgeS004G038082P01AtanDown ^ 2) 4 2 = q11EdgeS004G038082P01AtanH4 := by
  have hBridge1 : q11EdgeS004G038082P01AtanDown = N3.frac (20469379185) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20469379185 : Int) * (20469379185 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (418995484219311264225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G038082P01AtanDown * q11EdgeS004G038082P01AtanDown) = N3.frac (418995484219311264225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P01AtanDown ^ 2) = (q11EdgeS004G038082P01AtanDown * q11EdgeS004G038082P01AtanDown) := pow_two q11EdgeS004G038082P01AtanDown
  have hBridge8 : (q11EdgeS004G038082P01AtanDown ^ 2) = N3.frac (418995484219311264225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082P01AtanDown ^ 2)) = N3.frac (-418995484219311264225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (418995484219311264225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082P01AtanH4 = N3.frac (3320775044582256429063959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_330fc714116725a6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-418995484219311264225 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-418995484219311264225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G038082P01AtanDown ^ 2)) * q11EdgeS004G038082P01AtanH5) = N3.frac (-418995484219311264225) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-418995484219311264225 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3320775044582256429063959 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G038082P01AtanDown ^ 2)) * q11EdgeS004G038082P01AtanH5)) = N3.frac (3320775044582256429063959) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3320775044582256429063959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3320775044582256429063959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G038082P01AtanDown ^ 2)) * q11EdgeS004G038082P01AtanH5)) = q11EdgeS004G038082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082P01AtanDown ^ 2) 4 1 q11EdgeS004G038082P01AtanH5 q11EdgeS004G038082P01AtanH4 q11EdgeS004G038082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c4d84919eabd94a5 : q11EdgeS004G038082P01AtanH3 = N3.frac (1003700183638938308222278487610405003994374182471) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G038082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P01AtanH3_exact : hsum (-q11EdgeS004G038082P01AtanDown ^ 2) 3 3 = q11EdgeS004G038082P01AtanH3 := by
  have hBridge1 : q11EdgeS004G038082P01AtanDown = N3.frac (20469379185) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20469379185 : Int) * (20469379185 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (418995484219311264225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G038082P01AtanDown * q11EdgeS004G038082P01AtanDown) = N3.frac (418995484219311264225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P01AtanDown ^ 2) = (q11EdgeS004G038082P01AtanDown * q11EdgeS004G038082P01AtanDown) := pow_two q11EdgeS004G038082P01AtanDown
  have hBridge8 : (q11EdgeS004G038082P01AtanDown ^ 2) = N3.frac (418995484219311264225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082P01AtanDown ^ 2)) = N3.frac (-418995484219311264225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (418995484219311264225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082P01AtanH3 = N3.frac (1003700183638938308222278487610405003994374182471) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c4d84919eabd94a5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082P01AtanH4 = N3.frac (3320775044582256429063959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_330fc714116725a6
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-418995484219311264225 : Int) * (3320775044582256429063959 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-154598860865349720393547840291367431297062975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G038082P01AtanDown ^ 2)) * q11EdgeS004G038082P01AtanH4) = N3.frac (-154598860865349720393547840291367431297062975) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-154598860865349720393547840291367431297062975 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1003700183638938308222278487610405003994374182471 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G038082P01AtanDown ^ 2)) * q11EdgeS004G038082P01AtanH4)) = N3.frac (1003700183638938308222278487610405003994374182471) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1003700183638938308222278487610405003994374182471 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1003700183638938308222278487610405003994374182471 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G038082P01AtanDown ^ 2)) * q11EdgeS004G038082P01AtanH4)) = q11EdgeS004G038082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082P01AtanDown ^ 2) 3 2 q11EdgeS004G038082P01AtanH4 q11EdgeS004G038082P01AtanH3 q11EdgeS004G038082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ef31d7f6b209a4af : q11EdgeS004G038082P01AtanH2 = N3.frac (2123635145589219603560522530702263238077379045105719992301510381708183293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G038082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P01AtanH2_exact : hsum (-q11EdgeS004G038082P01AtanDown ^ 2) 2 4 = q11EdgeS004G038082P01AtanH2 := by
  have hBridge1 : q11EdgeS004G038082P01AtanDown = N3.frac (20469379185) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20469379185 : Int) * (20469379185 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (418995484219311264225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G038082P01AtanDown * q11EdgeS004G038082P01AtanDown) = N3.frac (418995484219311264225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P01AtanDown ^ 2) = (q11EdgeS004G038082P01AtanDown * q11EdgeS004G038082P01AtanDown) := pow_two q11EdgeS004G038082P01AtanDown
  have hBridge8 : (q11EdgeS004G038082P01AtanDown ^ 2) = N3.frac (418995484219311264225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082P01AtanDown ^ 2)) = N3.frac (-418995484219311264225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (418995484219311264225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082P01AtanH2 = N3.frac (2123635145589219603560522530702263238077379045105719992301510381708183293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ef31d7f6b209a4af
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082P01AtanH3 = N3.frac (1003700183638938308222278487610405003994374182471) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c4d84919eabd94a5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-418995484219311264225 : Int) * (1003700183638938308222278487610405003994374182471 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-420545844454808593876454975812120255512503664551813337709415844399975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G038082P01AtanDown ^ 2)) * q11EdgeS004G038082P01AtanH3) = N3.frac (-420545844454808593876454975812120255512503664551813337709415844399975) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-420545844454808593876454975812120255512503664551813337709415844399975 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2123635145589219603560522530702263238077379045105719992301510381708183293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G038082P01AtanDown ^ 2)) * q11EdgeS004G038082P01AtanH3)) = N3.frac (2123635145589219603560522530702263238077379045105719992301510381708183293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2123635145589219603560522530702263238077379045105719992301510381708183293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2123635145589219603560522530702263238077379045105719992301510381708183293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G038082P01AtanDown ^ 2)) * q11EdgeS004G038082P01AtanH3)) = q11EdgeS004G038082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082P01AtanDown ^ 2) 2 3 q11EdgeS004G038082P01AtanH3 q11EdgeS004G038082P01AtanH2 q11EdgeS004G038082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_326e72d1f4b7814d : q11EdgeS004G038082P01AtanH1 = N3.frac (641930974526407454135472856791911090278638590580926753278973904782813818986077910753584553055637) (((231 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G038082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P01AtanH1_exact : hsum (-q11EdgeS004G038082P01AtanDown ^ 2) 1 5 = q11EdgeS004G038082P01AtanH1 := by
  have hBridge1 : q11EdgeS004G038082P01AtanDown = N3.frac (20469379185) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20469379185 : Int) * (20469379185 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (418995484219311264225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G038082P01AtanDown * q11EdgeS004G038082P01AtanDown) = N3.frac (418995484219311264225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P01AtanDown ^ 2) = (q11EdgeS004G038082P01AtanDown * q11EdgeS004G038082P01AtanDown) := pow_two q11EdgeS004G038082P01AtanDown
  have hBridge8 : (q11EdgeS004G038082P01AtanDown ^ 2) = N3.frac (418995484219311264225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082P01AtanDown ^ 2)) = N3.frac (-418995484219311264225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (418995484219311264225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082P01AtanH1 = N3.frac (641930974526407454135472856791911090278638590580926753278973904782813818986077910753584553055637) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_326e72d1f4b7814d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082P01AtanH2 = N3.frac (2123635145589219603560522530702263238077379045105719992301510381708183293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ef31d7f6b209a4af
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-418995484219311264225 : Int) * (2123635145589219603560522530702263238077379045105719992301510381708183293 : Int) * (((77 * 2 ^ 312 : Nat) : Int) : Int) = (-177958707226260528301588588966502230568709678053404227219901273321069302960126561003170718585 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G038082P01AtanDown ^ 2)) * q11EdgeS004G038082P01AtanH2) = N3.frac (-177958707226260528301588588966502230568709678053404227219901273321069302960126561003170718585) (((77 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 312 : Nat) : Int) + (-177958707226260528301588588966502230568709678053404227219901273321069302960126561003170718585 : Int) * 3) * (((231 * 2 ^ 312 : Nat) : Int) : Int) = (641930974526407454135472856791911090278638590580926753278973904782813818986077910753584553055637 : Int) * 3 * ((77 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G038082P01AtanDown ^ 2)) * q11EdgeS004G038082P01AtanH2)) = N3.frac (641930974526407454135472856791911090278638590580926753278973904782813818986077910753584553055637) (((231 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (641930974526407454135472856791911090278638590580926753278973904782813818986077910753584553055637 : Int) * ((231 * 2 ^ 312 : Nat) : Int) = (641930974526407454135472856791911090278638590580926753278973904782813818986077910753584553055637 : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G038082P01AtanDown ^ 2)) * q11EdgeS004G038082P01AtanH2)) = q11EdgeS004G038082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082P01AtanDown ^ 2) 1 4 q11EdgeS004G038082P01AtanH2 q11EdgeS004G038082P01AtanH1 q11EdgeS004G038082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e4c83ded92231c03 : q11EdgeS004G038082P01AtanH0 = N3.frac (194083431142662971406246018633302960921033797701492274651992240735559056415892699300991989431131469059720272290487760473) (((77 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G038082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P01AtanH0_exact : hsum (-q11EdgeS004G038082P01AtanDown ^ 2) 0 6 = q11EdgeS004G038082P01AtanH0 := by
  have hBridge1 : q11EdgeS004G038082P01AtanDown = N3.frac (20469379185) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20469379185 : Int) * (20469379185 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (418995484219311264225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G038082P01AtanDown * q11EdgeS004G038082P01AtanDown) = N3.frac (418995484219311264225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P01AtanDown ^ 2) = (q11EdgeS004G038082P01AtanDown * q11EdgeS004G038082P01AtanDown) := pow_two q11EdgeS004G038082P01AtanDown
  have hBridge8 : (q11EdgeS004G038082P01AtanDown ^ 2) = N3.frac (418995484219311264225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082P01AtanDown ^ 2)) = N3.frac (-418995484219311264225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (418995484219311264225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082P01AtanH0 = N3.frac (194083431142662971406246018633302960921033797701492274651992240735559056415892699300991989431131469059720272290487760473) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e4c83ded92231c03
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082P01AtanH1 = N3.frac (641930974526407454135472856791911090278638590580926753278973904782813818986077910753584553055637) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_326e72d1f4b7814d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-418995484219311264225 : Int) * (641930974526407454135472856791911090278638590580926753278973904782813818986077910753584553055637 : Int) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (-89655393169022151865090980204767910399157423361446527656949160563860474045554592057514672941395218174790445744228775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G038082P01AtanDown ^ 2)) * q11EdgeS004G038082P01AtanH1) = N3.frac (-89655393169022151865090980204767910399157423361446527656949160563860474045554592057514672941395218174790445744228775) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 390 : Nat) : Int) + (-89655393169022151865090980204767910399157423361446527656949160563860474045554592057514672941395218174790445744228775 : Int) * 1) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (194083431142662971406246018633302960921033797701492274651992240735559056415892699300991989431131469059720272290487760473 : Int) * 1 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G038082P01AtanDown ^ 2)) * q11EdgeS004G038082P01AtanH1)) = N3.frac (194083431142662971406246018633302960921033797701492274651992240735559056415892699300991989431131469059720272290487760473) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (194083431142662971406246018633302960921033797701492274651992240735559056415892699300991989431131469059720272290487760473 : Int) * ((77 * 2 ^ 390 : Nat) : Int) = (194083431142662971406246018633302960921033797701492274651992240735559056415892699300991989431131469059720272290487760473 : Int) * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G038082P01AtanDown ^ 2)) * q11EdgeS004G038082P01AtanH1)) = q11EdgeS004G038082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082P01AtanDown ^ 2) 0 5 q11EdgeS004G038082P01AtanH1 q11EdgeS004G038082P01AtanH0 q11EdgeS004G038082P01AtanH1_exact hBridge33
theorem q11EdgeS004G038082P01AtanP0_exact : (q11EdgeS004G038082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G038082P01AtanP0 := by
  have hBridge1 : q11EdgeS004G038082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G038082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a74ec17667bc7960 : q11EdgeS004G038082P01AtanP1 = N3.frac (418995484219311264225) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G038082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P01AtanP1_exact : (q11EdgeS004G038082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G038082P01AtanP1 := by
  have hBridge1 : q11EdgeS004G038082P01AtanP1 = N3.frac (418995484219311264225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a74ec17667bc7960
  have hBridge2 : q11EdgeS004G038082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G038082P01AtanDown = N3.frac (20469379185) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20469379185 : Int) * (20469379185 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (418995484219311264225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G038082P01AtanDown * q11EdgeS004G038082P01AtanDown) = N3.frac (418995484219311264225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P01AtanDown ^ 2) = (q11EdgeS004G038082P01AtanDown * q11EdgeS004G038082P01AtanDown) := pow_two q11EdgeS004G038082P01AtanDown
  have hBridge10 : (q11EdgeS004G038082P01AtanDown ^ 2) = N3.frac (418995484219311264225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (418995484219311264225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (418995484219311264225 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082P01AtanP0 * (q11EdgeS004G038082P01AtanDown ^ 2)) = N3.frac (418995484219311264225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (418995484219311264225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (418995484219311264225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082P01AtanP0 * (q11EdgeS004G038082P01AtanDown ^ 2)) = q11EdgeS004G038082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P01AtanDown ^ 2) 0 q11EdgeS004G038082P01AtanP0 q11EdgeS004G038082P01AtanP1 q11EdgeS004G038082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f331ec4e96e7c3df : q11EdgeS004G038082P01AtanP2 = N3.frac (175557215796175114649308950415967764850625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G038082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P01AtanP2_exact : (q11EdgeS004G038082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G038082P01AtanP2 := by
  have hBridge1 : q11EdgeS004G038082P01AtanP2 = N3.frac (175557215796175114649308950415967764850625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f331ec4e96e7c3df
  have hBridge2 : q11EdgeS004G038082P01AtanP1 = N3.frac (418995484219311264225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a74ec17667bc7960
  have hBridge3 : q11EdgeS004G038082P01AtanDown = N3.frac (20469379185) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20469379185 : Int) * (20469379185 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (418995484219311264225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G038082P01AtanDown * q11EdgeS004G038082P01AtanDown) = N3.frac (418995484219311264225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P01AtanDown ^ 2) = (q11EdgeS004G038082P01AtanDown * q11EdgeS004G038082P01AtanDown) := pow_two q11EdgeS004G038082P01AtanDown
  have hBridge10 : (q11EdgeS004G038082P01AtanDown ^ 2) = N3.frac (418995484219311264225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (418995484219311264225 : Int) * (418995484219311264225 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (175557215796175114649308950415967764850625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082P01AtanP1 * (q11EdgeS004G038082P01AtanDown ^ 2)) = N3.frac (175557215796175114649308950415967764850625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (175557215796175114649308950415967764850625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (175557215796175114649308950415967764850625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082P01AtanP1 * (q11EdgeS004G038082P01AtanDown ^ 2)) = q11EdgeS004G038082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P01AtanDown ^ 2) 1 q11EdgeS004G038082P01AtanP1 q11EdgeS004G038082P01AtanP2 q11EdgeS004G038082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_571d26d24450895b : q11EdgeS004G038082P01AtanP3 = N3.frac (73557680640712512451322998258294678400319539713738087031390625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G038082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P01AtanP3_exact : (q11EdgeS004G038082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G038082P01AtanP3 := by
  have hBridge1 : q11EdgeS004G038082P01AtanP3 = N3.frac (73557680640712512451322998258294678400319539713738087031390625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_571d26d24450895b
  have hBridge2 : q11EdgeS004G038082P01AtanP2 = N3.frac (175557215796175114649308950415967764850625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f331ec4e96e7c3df
  have hBridge3 : q11EdgeS004G038082P01AtanDown = N3.frac (20469379185) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20469379185 : Int) * (20469379185 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (418995484219311264225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G038082P01AtanDown * q11EdgeS004G038082P01AtanDown) = N3.frac (418995484219311264225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P01AtanDown ^ 2) = (q11EdgeS004G038082P01AtanDown * q11EdgeS004G038082P01AtanDown) := pow_two q11EdgeS004G038082P01AtanDown
  have hBridge10 : (q11EdgeS004G038082P01AtanDown ^ 2) = N3.frac (418995484219311264225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (175557215796175114649308950415967764850625 : Int) * (418995484219311264225 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (73557680640712512451322998258294678400319539713738087031390625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082P01AtanP2 * (q11EdgeS004G038082P01AtanDown ^ 2)) = N3.frac (73557680640712512451322998258294678400319539713738087031390625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (73557680640712512451322998258294678400319539713738087031390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (73557680640712512451322998258294678400319539713738087031390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082P01AtanP2 * (q11EdgeS004G038082P01AtanDown ^ 2)) = q11EdgeS004G038082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P01AtanDown ^ 2) 2 q11EdgeS004G038082P01AtanP2 q11EdgeS004G038082P01AtanP3 q11EdgeS004G038082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f6ccc49d5cf10c11 : q11EdgeS004G038082P01AtanP4 = N3.frac (30820336018104797194171575206041036312810310309578790123541632582324855228562890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G038082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P01AtanP4_exact : (q11EdgeS004G038082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G038082P01AtanP4 := by
  have hBridge1 : q11EdgeS004G038082P01AtanP4 = N3.frac (30820336018104797194171575206041036312810310309578790123541632582324855228562890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f6ccc49d5cf10c11
  have hBridge2 : q11EdgeS004G038082P01AtanP3 = N3.frac (73557680640712512451322998258294678400319539713738087031390625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_571d26d24450895b
  have hBridge3 : q11EdgeS004G038082P01AtanDown = N3.frac (20469379185) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20469379185 : Int) * (20469379185 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (418995484219311264225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G038082P01AtanDown * q11EdgeS004G038082P01AtanDown) = N3.frac (418995484219311264225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P01AtanDown ^ 2) = (q11EdgeS004G038082P01AtanDown * q11EdgeS004G038082P01AtanDown) := pow_two q11EdgeS004G038082P01AtanDown
  have hBridge10 : (q11EdgeS004G038082P01AtanDown ^ 2) = N3.frac (418995484219311264225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (73557680640712512451322998258294678400319539713738087031390625 : Int) * (418995484219311264225 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (30820336018104797194171575206041036312810310309578790123541632582324855228562890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082P01AtanP3 * (q11EdgeS004G038082P01AtanDown ^ 2)) = N3.frac (30820336018104797194171575206041036312810310309578790123541632582324855228562890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30820336018104797194171575206041036312810310309578790123541632582324855228562890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (30820336018104797194171575206041036312810310309578790123541632582324855228562890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082P01AtanP3 * (q11EdgeS004G038082P01AtanDown ^ 2)) = q11EdgeS004G038082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P01AtanDown ^ 2) 3 q11EdgeS004G038082P01AtanP3 q11EdgeS004G038082P01AtanP4 q11EdgeS004G038082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_00c33aad74a6e744 : q11EdgeS004G038082P01AtanP5 = N3.frac (12913581613707699119063626693688564693744055899343716720556021727221231937771754371677166372889150390625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G038082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P01AtanP5_exact : (q11EdgeS004G038082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G038082P01AtanP5 := by
  have hBridge1 : q11EdgeS004G038082P01AtanP5 = N3.frac (12913581613707699119063626693688564693744055899343716720556021727221231937771754371677166372889150390625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_00c33aad74a6e744
  have hBridge2 : q11EdgeS004G038082P01AtanP4 = N3.frac (30820336018104797194171575206041036312810310309578790123541632582324855228562890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f6ccc49d5cf10c11
  have hBridge3 : q11EdgeS004G038082P01AtanDown = N3.frac (20469379185) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20469379185 : Int) * (20469379185 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (418995484219311264225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G038082P01AtanDown * q11EdgeS004G038082P01AtanDown) = N3.frac (418995484219311264225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P01AtanDown ^ 2) = (q11EdgeS004G038082P01AtanDown * q11EdgeS004G038082P01AtanDown) := pow_two q11EdgeS004G038082P01AtanDown
  have hBridge10 : (q11EdgeS004G038082P01AtanDown ^ 2) = N3.frac (418995484219311264225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (30820336018104797194171575206041036312810310309578790123541632582324855228562890625 : Int) * (418995484219311264225 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (12913581613707699119063626693688564693744055899343716720556021727221231937771754371677166372889150390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082P01AtanP4 * (q11EdgeS004G038082P01AtanDown ^ 2)) = N3.frac (12913581613707699119063626693688564693744055899343716720556021727221231937771754371677166372889150390625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12913581613707699119063626693688564693744055899343716720556021727221231937771754371677166372889150390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (12913581613707699119063626693688564693744055899343716720556021727221231937771754371677166372889150390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082P01AtanP4 * (q11EdgeS004G038082P01AtanDown ^ 2)) = q11EdgeS004G038082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P01AtanDown ^ 2) 4 q11EdgeS004G038082P01AtanP4 q11EdgeS004G038082P01AtanP5 q11EdgeS004G038082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6c377e852e9848f5 : q11EdgeS004G038082P01AtanP6 = N3.frac (5410732381241052336293388976735122677526898425079284717552402934506988220776390577024660196905903937072688275454121337890625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G038082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P01AtanP6_exact : (q11EdgeS004G038082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G038082P01AtanP6 := by
  have hBridge1 : q11EdgeS004G038082P01AtanP6 = N3.frac (5410732381241052336293388976735122677526898425079284717552402934506988220776390577024660196905903937072688275454121337890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6c377e852e9848f5
  have hBridge2 : q11EdgeS004G038082P01AtanP5 = N3.frac (12913581613707699119063626693688564693744055899343716720556021727221231937771754371677166372889150390625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_00c33aad74a6e744
  have hBridge3 : q11EdgeS004G038082P01AtanDown = N3.frac (20469379185) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20469379185 : Int) * (20469379185 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (418995484219311264225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G038082P01AtanDown * q11EdgeS004G038082P01AtanDown) = N3.frac (418995484219311264225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P01AtanDown ^ 2) = (q11EdgeS004G038082P01AtanDown * q11EdgeS004G038082P01AtanDown) := pow_two q11EdgeS004G038082P01AtanDown
  have hBridge10 : (q11EdgeS004G038082P01AtanDown ^ 2) = N3.frac (418995484219311264225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12913581613707699119063626693688564693744055899343716720556021727221231937771754371677166372889150390625 : Int) * (418995484219311264225 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (5410732381241052336293388976735122677526898425079284717552402934506988220776390577024660196905903937072688275454121337890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082P01AtanP5 * (q11EdgeS004G038082P01AtanDown ^ 2)) = N3.frac (5410732381241052336293388976735122677526898425079284717552402934506988220776390577024660196905903937072688275454121337890625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5410732381241052336293388976735122677526898425079284717552402934506988220776390577024660196905903937072688275454121337890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (5410732381241052336293388976735122677526898425079284717552402934506988220776390577024660196905903937072688275454121337890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082P01AtanP5 * (q11EdgeS004G038082P01AtanDown ^ 2)) = q11EdgeS004G038082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P01AtanDown ^ 2) 5 q11EdgeS004G038082P01AtanP5 q11EdgeS004G038082P01AtanP6 q11EdgeS004G038082P01AtanP5_exact hBridge19
def q11EdgeS004G038082P01AtanSeries : QI := ⟨((15609038313048662161964212388302317302425008258292874751189933727327890902332952372524296495913518635356901772998258143323019330704421087984776970450871235 : Rat) / (1001 * 2 ^ 507)), ((15609038313430116072924958277027960005538589887238900761467424903716729353926506561868640553712452338791038737532771489093139542189151705580196276309220413 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS004G038082P01AtanShifted : QI := ⟨((136137849609440787785081107966830110386729902585015281338443755502705311004750936485735007913076484697176269975305651372684285714121780130714888128850963045798314153395103 : Rat) / (477313995361328125 * 2 ^ 507)), ((136137849609622679184169089610761575329964647419162330591169692911373945541942551278442339326757835331180014384353754129955837332959435500651682550287778489619809628011617 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS004G038082P01AtanPositive : QI := ⟨((178008376769236057387729898939930135511634647474662628147542632482948661258522694660801990476029265247795094475209140488238460836796045394084425468085362571354106926515103 : Rat) / (477313995361328125 * 2 ^ 507)), ((178008376769417948787817839079498819086425545533457024431325960848675739354757514610816520965089363205235775335190540993711928218210509733467089785091767638724913270307937 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS004G038082P01AtanValue : QI := ⟨((122331502353 : Rat) / 137438953472), ((489326009413 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_38431851f02c1ade : q11EdgeS004G038082P01AtanSeries.lo = N3.frac (15609038313048662161964212388302317302425008258292874751189933727327890902332952372524296495913518635356901772998258143323019330704421087984776970450871235) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G038082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d996816baa332613 : q11EdgeS004G038082P01AtanSeries.hi = N3.frac (15609038313430116072924958277027960005538589887238900761467424903716729353926506561868640553712452338791038737532771489093139542189151705580196276309220413) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G038082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P01AtanSeries_exact : atser q11EdgeS004G038082P01AtanRatio = q11EdgeS004G038082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G038082P01AtanRatio q11EdgeS004G038082P01AtanDown q11EdgeS004G038082P01AtanUp q11EdgeS004G038082P01AtanH0 q11EdgeS004G038082P01AtanP6 q11EdgeS004G038082P01AtanSeries
    q11EdgeS004G038082P01AtanDown_exact q11EdgeS004G038082P01AtanUp_exact q11EdgeS004G038082P01AtanH0_exact q11EdgeS004G038082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082P01AtanDown = N3.frac (20469379185) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G038082P01AtanUp = N3.frac (40938758371) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G038082P01AtanH0 = N3.frac (194083431142662971406246018633302960921033797701492274651992240735559056415892699300991989431131469059720272290487760473) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e4c83ded92231c03
  have hBridge7 : q11EdgeS004G038082P01AtanP6 = N3.frac (5410732381241052336293388976735122677526898425079284717552402934506988220776390577024660196905903937072688275454121337890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6c377e852e9848f5
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (20469379185 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20469379185 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G038082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (20469379185 : Int) * (194083431142662971406246018633302960921033797701492274651992240735559056415892699300991989431131469059720272290487760473 : Int) * (((77 * 2 ^ 429 : Nat) : Int) : Int) = (3972767345585006192373262432801653776075877647352426810199793091293961638737714722265189478313342483769509663545442437723291954505 : Int) * 549755813888 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G038082P01AtanDown * q11EdgeS004G038082P01AtanH0) = N3.frac (3972767345585006192373262432801653776075877647352426810199793091293961638737714722265189478313342483769509663545442437723291954505) (((77 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (20469379185 : Int) * (5410732381241052336293388976735122677526898425079284717552402934506988220776390577024660196905903937072688275454121337890625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (110754332780181081160019516373490369393790561899927192572155760774330262923400433816778718666243711453125235217574137736282711181640625 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G038082P01AtanDown * q11EdgeS004G038082P01AtanP6) = N3.frac (110754332780181081160019516373490369393790561899927192572155760774330262923400433816778718666243711453125235217574137736282711181640625) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (110754332780181081160019516373490369393790561899927192572155760774330262923400433816778718666243711453125235217574137736282711181640625 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (110754332780181081160019516373490369393790561899927192572155760774330262923400433816778718666243711453125235217574137736282711181640625 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G038082P01AtanDown * q11EdgeS004G038082P01AtanP6) / (13 : Rat)) = N3.frac (110754332780181081160019516373490369393790561899927192572155760774330262923400433816778718666243711453125235217574137736282711181640625) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((3972767345585006192373262432801653776075877647352426810199793091293961638737714722265189478313342483769509663545442437723291954505 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (110754332780181081160019516373490369393790561899927192572155760774330262923400433816778718666243711453125235217574137736282711181640625 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (15609038313048662161964212388302317302425008258292874751189933727327890902332952372524296495913518635356901772998258143323019330704421087984776970450871235 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G038082P01AtanDown * q11EdgeS004G038082P01AtanH0) - ((q11EdgeS004G038082P01AtanDown * q11EdgeS004G038082P01AtanP6) / (13 : Rat))) = N3.frac (15609038313048662161964212388302317302425008258292874751189933727327890902332952372524296495913518635356901772998258143323019330704421087984776970450871235) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((3972767345585006192373262432801653776075877647352426810199793091293961638737714722265189478313342483769509663545442437723291954505 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (110754332780181081160019516373490369393790561899927192572155760774330262923400433816778718666243711453125235217574137736282711181640625 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (15609038313048662179020379636450203801068013779810391637833680259916678558444939531771156986117185443140824447599789707104305554210838299372314492423527485 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G038082P01AtanDown * q11EdgeS004G038082P01AtanH0) + ((q11EdgeS004G038082P01AtanDown * q11EdgeS004G038082P01AtanP6) / (13 : Rat))) = N3.frac (15609038313048662179020379636450203801068013779810391637833680259916678558444939531771156986117185443140824447599789707104305554210838299372314492423527485) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((40938758371 : Int) * 549755813888 - (20469379185 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G038082P01AtanUp - q11EdgeS004G038082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((15609038313048662179020379636450203801068013779810391637833680259916678558444939531771156986117185443140824447599789707104305554210838299372314492423527485 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 507 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (15609038313430116072924958277027960005538589887238900761467424903716729353926506561868640553712452338791038737532771489093139542189151705580196276309220413 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G038082P01AtanDown * q11EdgeS004G038082P01AtanH0) + ((q11EdgeS004G038082P01AtanDown * q11EdgeS004G038082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G038082P01AtanUp - q11EdgeS004G038082P01AtanDown)) = N3.frac (15609038313430116072924958277027960005538589887238900761467424903716729353926506561868640553712452338791038737532771489093139542189151705580196276309220413) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G038082P01AtanSeries.lo = N3.frac (15609038313048662161964212388302317302425008258292874751189933727327890902332952372524296495913518635356901772998258143323019330704421087984776970450871235) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_38431851f02c1ade
  have hBridge52 : q11EdgeS004G038082P01AtanSeries.hi = N3.frac (15609038313430116072924958277027960005538589887238900761467424903716729353926506561868640553712452338791038737532771489093139542189151705580196276309220413) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d996816baa332613
  have hInt53 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (15609038313048662161964212388302317302425008258292874751189933727327890902332952372524296495913518635356901772998258143323019330704421087984776970450871235 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (15609038313048662161964212388302317302425008258292874751189933727327890902332952372524296495913518635356901772998258143323019330704421087984776970450871235 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G038082P01AtanDown * q11EdgeS004G038082P01AtanH0) - ((q11EdgeS004G038082P01AtanDown * q11EdgeS004G038082P01AtanP6) / (13 : Rat))) = q11EdgeS004G038082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (15609038313430116072924958277027960005538589887238900761467424903716729353926506561868640553712452338791038737532771489093139542189151705580196276309220413 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (15609038313430116072924958277027960005538589887238900761467424903716729353926506561868640553712452338791038737532771489093139542189151705580196276309220413 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G038082P01AtanDown * q11EdgeS004G038082P01AtanH0) + ((q11EdgeS004G038082P01AtanDown * q11EdgeS004G038082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G038082P01AtanUp - q11EdgeS004G038082P01AtanDown)) = q11EdgeS004G038082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a0f27ad28d4bd6cd : q11EdgeS004G038082P01AtanShifted.lo = N3.frac (136137849609440787785081107966830110386729902585015281338443755502705311004750936485735007913076484697176269975305651372684285714121780130714888128850963045798314153395103) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G038082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dd7b32c7e60fca22 : q11EdgeS004G038082P01AtanShifted.hi = N3.frac (136137849609622679184169089610761575329964647419162330591169692911373945541942551278442339326757835331180014384353754129955837332959435500651682550287778489619809628011617) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G038082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P01AtanShifted_exact : atanS q11EdgeS004G038082P01AtanReduced = q11EdgeS004G038082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G038082P01AtanReduced q11EdgeS004G038082P01AtanRatio q11EdgeS004G038082P01AtanIndex q11EdgeS004G038082P01AtanSeries q11EdgeS004G038082P01AtanShifted
    q11EdgeS004G038082P01AtanIndex_exact q11EdgeS004G038082P01AtanRatio_exact q11EdgeS004G038082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G038082P01AtanSeries.lo = N3.frac (15609038313048662161964212388302317302425008258292874751189933727327890902332952372524296495913518635356901772998258143323019330704421087984776970450871235) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_38431851f02c1ade
  have hBridge9 : q11EdgeS004G038082P01AtanSeries.hi = N3.frac (15609038313430116072924958277027960005538589887238900761467424903716729353926506561868640553712452338791038737532771489093139542189151705580196276309220413) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d996816baa332613
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (15609038313048662161964212388302317302425008258292874751189933727327890902332952372524296495913518635356901772998258143323019330704421087984776970450871235 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (136137849609440787785081107966830110386729902585015281338443755502705311004750936485735007913076484697176269975305651372684285714121780130714888128850963045798314153395103 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G038082P01AtanSeries.lo) = N3.frac (136137849609440787785081107966830110386729902585015281338443755502705311004750936485735007913076484697176269975305651372684285714121780130714888128850963045798314153395103) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (15609038313430116072924958277027960005538589887238900761467424903716729353926506561868640553712452338791038737532771489093139542189151705580196276309220413 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (136137849609622679184169089610761575329964647419162330591169692911373945541942551278442339326757835331180014384353754129955837332959435500651682550287778489619809628011617 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G038082P01AtanSeries.hi) = N3.frac (136137849609622679184169089610761575329964647419162330591169692911373945541942551278442339326757835331180014384353754129955837332959435500651682550287778489619809628011617) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G038082P01AtanShifted.lo = N3.frac (136137849609440787785081107966830110386729902585015281338443755502705311004750936485735007913076484697176269975305651372684285714121780130714888128850963045798314153395103) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a0f27ad28d4bd6cd
  have hBridge21 : q11EdgeS004G038082P01AtanShifted.hi = N3.frac (136137849609622679184169089610761575329964647419162330591169692911373945541942551278442339326757835331180014384353754129955837332959435500651682550287778489619809628011617) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dd7b32c7e60fca22
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (136137849609440787785081107966830110386729902585015281338443755502705311004750936485735007913076484697176269975305651372684285714121780130714888128850963045798314153395103 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (136137849609440787785081107966830110386729902585015281338443755502705311004750936485735007913076484697176269975305651372684285714121780130714888128850963045798314153395103 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G038082P01AtanSeries.lo) = q11EdgeS004G038082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (136137849609622679184169089610761575329964647419162330591169692911373945541942551278442339326757835331180014384353754129955837332959435500651682550287778489619809628011617 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (136137849609622679184169089610761575329964647419162330591169692911373945541942551278442339326757835331180014384353754129955837332959435500651682550287778489619809628011617 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G038082P01AtanSeries.hi) = q11EdgeS004G038082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G038082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_e215c98f90845889 : q11EdgeS004G038082P01AtanPositive.lo = N3.frac (178008376769236057387729898939930135511634647474662628147542632482948661258522694660801990476029265247795094475209140488238460836796045394084425468085362571354106926515103) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G038082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_233435ec68071413 : q11EdgeS004G038082P01AtanPositive.hi = N3.frac (178008376769417948787817839079498819086425545533457024431325960848675739354757514610816520965089363205235775335190540993711928218210509733467089785091767638724913270307937) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G038082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P01AtanPositive_exact : atanP q11EdgeS004G038082P01AtanMagnitude = q11EdgeS004G038082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G038082P01AtanMagnitude q11EdgeS004G038082P01AtanReduced q11EdgeS004G038082P01AtanShifted q11EdgeS004G038082P01AtanPositive
    q11EdgeS004G038082P01AtanReduced_exact q11EdgeS004G038082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082P01AtanMagnitude = N3.frac (181501705821812603303) (146988931885000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (146988931885000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 146988931884999999999 rfl
  have hInt7 : (1 : Int) * 146988931885000000000 < (181501705821812603303 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34512773936812603302 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G038082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G038082P01AtanShifted.lo = N3.frac (136137849609440787785081107966830110386729902585015281338443755502705311004750936485735007913076484697176269975305651372684285714121780130714888128850963045798314153395103) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a0f27ad28d4bd6cd
  have hBridge24 : q11EdgeS004G038082P01AtanShifted.hi = N3.frac (136137849609622679184169089610761575329964647419162330591169692911373945541942551278442339326757835331180014384353754129955837332959435500651682550287778489619809628011617) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dd7b32c7e60fca22
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (136137849609622679184169089610761575329964647419162330591169692911373945541942551278442339326757835331180014384353754129955837332959435500651682550287778489619809628011617 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (178008376769236057387729898939930135511634647474662628147542632482948661258522694660801990476029265247795094475209140488238460836796045394084425468085362571354106926515103 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G038082P01AtanShifted.hi) = N3.frac (178008376769236057387729898939930135511634647474662628147542632482948661258522694660801990476029265247795094475209140488238460836796045394084425468085362571354106926515103) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (136137849609440787785081107966830110386729902585015281338443755502705311004750936485735007913076484697176269975305651372684285714121780130714888128850963045798314153395103 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (178008376769417948787817839079498819086425545533457024431325960848675739354757514610816520965089363205235775335190540993711928218210509733467089785091767638724913270307937 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G038082P01AtanShifted.lo) = N3.frac (178008376769417948787817839079498819086425545533457024431325960848675739354757514610816520965089363205235775335190540993711928218210509733467089785091767638724913270307937) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G038082P01AtanPositive.lo = N3.frac (178008376769236057387729898939930135511634647474662628147542632482948661258522694660801990476029265247795094475209140488238460836796045394084425468085362571354106926515103) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e215c98f90845889
  have hBridge46 : q11EdgeS004G038082P01AtanPositive.hi = N3.frac (178008376769417948787817839079498819086425545533457024431325960848675739354757514610816520965089363205235775335190540993711928218210509733467089785091767638724913270307937) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_233435ec68071413
  have hInt47 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (178008376769236057387729898939930135511634647474662628147542632482948661258522694660801990476029265247795094475209140488238460836796045394084425468085362571354106926515103 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (178008376769236057387729898939930135511634647474662628147542632482948661258522694660801990476029265247795094475209140488238460836796045394084425468085362571354106926515103 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G038082P01AtanShifted.hi) = q11EdgeS004G038082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (178008376769417948787817839079498819086425545533457024431325960848675739354757514610816520965089363205235775335190540993711928218210509733467089785091767638724913270307937 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (178008376769417948787817839079498819086425545533457024431325960848675739354757514610816520965089363205235775335190540993711928218210509733467089785091767638724913270307937 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G038082P01AtanShifted.lo) = q11EdgeS004G038082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G038082P01AtanValue_exact : atanI q11EdgeS004G038082P01AtanArgument = q11EdgeS004G038082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G038082P01AtanArgument q11EdgeS004G038082P01AtanMagnitude q11EdgeS004G038082P01AtanPositive q11EdgeS004G038082P01AtanValue
    q11EdgeS004G038082P01AtanMagnitude_exact q11EdgeS004G038082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082P01AtanArgument = N3.frac (181501705821812603303) (146988931885000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (146988931885000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 146988931884999999999 rfl
  have hInt7 : (0 : Int) * 146988931885000000000 ≤ (181501705821812603303 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 181501705821812603303 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G038082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G038082P01AtanPositive.lo = N3.frac (178008376769236057387729898939930135511634647474662628147542632482948661258522694660801990476029265247795094475209140488238460836796045394084425468085362571354106926515103) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e215c98f90845889
  have hBridge10 : q11EdgeS004G038082P01AtanPositive.hi = N3.frac (178008376769417948787817839079498819086425545533457024431325960848675739354757514610816520965089363205235775335190540993711928218210509733467089785091767638724913270307937) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_233435ec68071413
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (978652018824 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (178008376769236057387729898939930135511634647474662628147542632482948661258522694660801990476029265247795094475209140488238460836796045394084425468085362571354106926515103 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 191439361436254348745806660106016325168777668360321528023240970942872658387351138786694493276836915308593273858636279909459254222303160909943335939163055275377314578300928 rfl
  have hInt13 : (178008376769236057387729898939930135511634647474662628147542632482948661258522694660801990476029265247795094475209140488238460836796045394084425468085362571354106926515103 : Int) * 1099511627776 < ((978652018824 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8552337691189377565423984823453081042700523051367183785400060518567156688398325900692796909822634331789878656725513979714724891614763799918837896100944724622685421699071 rfl
  have hBridge14 : (rdn q11EdgeS004G038082P01AtanPositive.lo) = N3.frac (978652018824) 1099511627776 := root129_rdn_cert (978652018824 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((978652018826 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (178008376769417948787817839079498819086425545533457024431325960848675739354757514610816520965089363205235775335190540993711928218210509733467089785091767638724913270307937 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 191439371697957354838587919048361882411204687038445419306293426832854903282357046978156868565793148988087328200595804138143210214122982347584877146789282920703299642458111 rfl
  have hInt17 : (178008376769417948787817839079498819086425545533457024431325960848675739354757514610816520965089363205235775335190540993711928218210509733467089785091767638724913270307937 : Int) * 1099511627776 ≤ (978652018826 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8552327429486371472642725881107523800273504373243292502347604628584911793392417709230421620866400652295824314765989751030768899794942362277296688474717079296700357541888 rfl
  have hBridge18 : (rup q11EdgeS004G038082P01AtanPositive.hi) = N3.frac (978652018826) 1099511627776 := root129_rup_cert (978652018826 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G038082P01AtanValue.lo = N3.frac (122331502353) (137438953472) := rfl
  have hBridge20 : q11EdgeS004G038082P01AtanValue.hi = N3.frac (489326009413) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (978652018824 : Int) * 137438953472 = (122331502353 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G038082P01AtanPositive.lo) = q11EdgeS004G038082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (978652018826 : Int) * 549755813888 = (489326009413 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G038082P01AtanPositive.hi) = q11EdgeS004G038082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G038082P01 : EV := ⟨⟨((158346657755 : Rat) / 549755813888), ((316693316563 : Rat) / 1099511627776)⟩, ⟨((553324551099 : Rat) / 1099511627776), ((1106649103831 : Rat) / 2199023255552)⟩, ⟨((122331502353 : Rat) / 137438953472), ((489326009413 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G038082P01AtU_exact : edge q11EdgeS004G038082P01U q11EdgeS004G038082Y = q11EdgeS004G038082P01 := by
  refine q11Edge082_exact q11EdgeS004G038082P01U q11EdgeS004G038082Y q11EdgeS004G038082P01LogArgument q11EdgeS004G038082P01AtanArgument q11EdgeS004G038082P01LogValue q11EdgeS004G038082P01AtanValue q11EdgeS004G038082P01
    q11EdgeS004G038082P01LogArgument_exact q11EdgeS004G038082P01AtanArgument_exact q11EdgeS004G038082P01LogValue_exact q11EdgeS004G038082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082P01U = N3.frac (181501705821812603303) (141200103157249422500) := rfl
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
  have hInt17 : 0 < (141200103157249422500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141200103157249422499 rfl
  have hInt18 : (0 : Int) * 141200103157249422500 ≤ (181501705821812603303 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 181501705821812603303 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G038082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (56480041262899769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56480041262899768 rfl
  have hInt22 : (0 : Int) * 56480041262899769 ≤ (58795572754000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58795572754000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G038082P01LogValue.lo = N3.frac (553324551099) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G038082P01LogValue.hi = N3.frac (1106649103831) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (553324551099 : Int) * (1099511627776 : Int) = (553324551099 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P01LogValue.lo) = N3.frac (553324551099) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1106649103831 : Int) * (2199023255552 : Int) = (1106649103831 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P01LogValue.hi) = N3.frac (1106649103831) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G038082P01AtanValue.lo = N3.frac (122331502353) (137438953472) := rfl
  have hBridge37 : q11EdgeS004G038082P01AtanValue.hi = N3.frac (489326009413) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((553324551099 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-546187076677 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P01LogValue.lo) - (1 : Rat)) = N3.frac (-546187076677) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (141200103157249422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (155251155264566429427810959360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (181501705821812603303 : Int) * (-546187076677 : Int) * (155251155264566429427810959360000 : Int) = (-99133886114704657659380644464131 : Int) * 141200103157249422500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G038082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P01LogValue.lo) - (1 : Rat))) = N3.frac (-99133886114704657659380644464131) (155251155264566429427810959360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (56480041262899769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (60644982525221261495238656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (58795572754000000 : Int) * (122331502353 : Int) * (60644982525221261495238656 : Int) = (56191802708608856954390625 : Int) * 56480041262899769 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS004G038082Y * q11EdgeS004G038082P01AtanValue.lo) = N3.frac (56191802708608856954390625) (60644982525221261495238656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (155251155264566429427810959360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (60644982525221261495238656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (155251155264566429427810959360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-99133886114704657659380644464131 : Int) * 60644982525221261495238656 + (56191802708608856954390625 : Int) * 155251155264566429427810959360000) * (155251155264566429427810959360000 : Int) = (44717128819334016143859355535869 : Int) * 155251155264566429427810959360000 * 60644982525221261495238656 := rfl
  have hBridge57 : ((q11EdgeS004G038082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082P01AtanValue.lo)) = N3.frac (44717128819334016143859355535869) (155251155264566429427810959360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1106649103831 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1092374151721 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P01LogValue.hi) - (1 : Rat)) = N3.frac (-1092374151721) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (141200103157249422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (310502310529132858855621918720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (181501705821812603303 : Int) * (-1092374151721 : Int) * (310502310529132858855621918720000 : Int) = (-198267771933017029711741307734463 : Int) * 141200103157249422500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G038082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P01LogValue.hi) - (1 : Rat))) = N3.frac (-198267771933017029711741307734463) (310502310529132858855621918720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (56480041262899769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (242579930100885045980954624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (58795572754000000 : Int) * (489326009413 : Int) * (242579930100885045980954624 : Int) = (224767210834894768229703125 : Int) * 56480041262899769 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G038082Y * q11EdgeS004G038082P01AtanValue.hi) = N3.frac (224767210834894768229703125) (242579930100885045980954624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (310502310529132858855621918720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (242579930100885045980954624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (310502310529132858855621918720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-198267771933017029711741307734463 : Int) * 242579930100885045980954624 + (224767210834894768229703125 : Int) * 310502310529132858855621918720000) * (310502310529132858855621918720000 : Int) = (89434257935648273622278692265537 : Int) * 310502310529132858855621918720000 * 242579930100885045980954624 := rfl
  have hBridge77 : ((q11EdgeS004G038082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082P01AtanValue.hi)) = N3.frac (89434257935648273622278692265537) (310502310529132858855621918720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (155251155264566429427810959360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (316693315510 : Int) * 155251155264566429427810959360000 ≤ (44717128819334016143859355535869 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 121691352446377670817373271097344 rfl
  have hInt80 : (44717128819334016143859355535869 : Int) * 1099511627776 < ((316693315510 : Int)+1) * 155251155264566429427810959360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33559802818188758610437688262655 rfl
  have hBridge81 : (rdn ((q11EdgeS004G038082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082P01AtanValue.lo))) = N3.frac (316693315510) 1099511627776 := root129_rdn_cert (316693315510 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (310502310529132858855621918720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((316693316563 : Int)-1) * 310502310529132858855621918720000 < (89434257935648273622278692265537 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 128180595316351352622374256115711 rfl
  have hInt84 : (89434257935648273622278692265537 : Int) * 1099511627776 ≤ (316693316563 : Int) * 310502310529132858855621918720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 182321715212781506233247662604288 rfl
  have hBridge85 : (rup ((q11EdgeS004G038082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082P01AtanValue.hi))) = N3.frac (316693316563) 1099511627776 := root129_rup_cert (316693316563 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G038082P01.g.lo = N3.frac (158346657755) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (316693315510 : Int) * 549755813888 = (158346657755 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G038082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082P01AtanValue.lo))) = q11EdgeS004G038082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G038082P01.g.hi = N3.frac (316693316563) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (316693316563 : Int) * 1099511627776 = (316693316563 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G038082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082P01AtanValue.hi))) = q11EdgeS004G038082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G038082P01.l.lo = N3.frac (553324551099) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (553324551099 : Int) * 1099511627776 = (553324551099 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P01LogValue.lo) = q11EdgeS004G038082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G038082P01.l.hi = N3.frac (1106649103831) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1106649103831 : Int) * 2199023255552 = (1106649103831 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P01LogValue.hi) = q11EdgeS004G038082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G038082P01.a.lo = N3.frac (122331502353) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (122331502353 : Int) * 137438953472 = (122331502353 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS004G038082P01AtanValue.lo = q11EdgeS004G038082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G038082P01.a.hi = N3.frac (489326009413) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (489326009413 : Int) * 549755813888 = (489326009413 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G038082P01AtanValue.hi = q11EdgeS004G038082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G038082P01_exact : edge (q11EdgeS004G038082X - pinnedEdge 1) q11EdgeS004G038082Y = q11EdgeS004G038082P01 := by
  rw [q11EdgeS004G038082P01U_exact]
  exact q11EdgeS004G038082P01AtU_exact

end Li2Lean.P0.Q11Data
end
