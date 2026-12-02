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
def q11EdgeS004G038082P05U : Rat := ((110901654243187892053 : Rat) / 141200103157249422500)
def q11EdgeS004G038082P05LogArgument : Rat := ((33904923010568764635267662165181580554809 : Rat) / 19937469131617878332108415876583506250000)
def q11EdgeS004G038082P05AtanArgument : Rat := ((110901654243187892053 : Rat) / 146988931885000000000)
theorem q11EdgeS004G038082P05U_exact : q11EdgeS004G038082X - pinnedEdge 5 = q11EdgeS004G038082P05U := by
  have hBridge1 : q11EdgeS004G038082X = N3.frac (468903489011562273481) (282400206314498845000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (141200103157249422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((468903489011562273481 : Int) * 32 - (28 : Int) * 282400206314498845000) * (141200103157249422500 : Int) = (110901654243187892053 : Int) * 282400206314498845000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G038082X - pinnedEdge 5) = N3.frac (110901654243187892053) (141200103157249422500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G038082P05U = N3.frac (110901654243187892053) (141200103157249422500) := rfl
  have hInt9 : (141200103157249422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (141200103157249422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (110901654243187892053 : Int) * 141200103157249422500 = (110901654243187892053 : Int) * 141200103157249422500 := rfl
  have hBridge12 : (q11EdgeS004G038082X - pinnedEdge 5) = q11EdgeS004G038082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G038082P05LogArgument_exact : q11EdgeS004G038082P05U ^ 2 + q11EdgeS004G038082Y ^ 2 = q11EdgeS004G038082P05LogArgument := by
  have hBridge1 : q11EdgeS004G038082P05U = N3.frac (110901654243187892053) (141200103157249422500) := rfl
  have hInt2 : (141200103157249422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (141200103157249422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19937469131617878332108415876583506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (110901654243187892053 : Int) * (110901654243187892053 : Int) * (19937469131617878332108415876583506250000 : Int) = (12299176913875594982042662165181580554809 : Int) * 141200103157249422500 * 141200103157249422500 := rfl
  have hBridge6 : (q11EdgeS004G038082P05U * q11EdgeS004G038082P05U) = N3.frac (12299176913875594982042662165181580554809) (19937469131617878332108415876583506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P05U ^ 2) = (q11EdgeS004G038082P05U * q11EdgeS004G038082P05U) := pow_two q11EdgeS004G038082P05U
  have hBridge8 : (q11EdgeS004G038082P05U ^ 2) = N3.frac (12299176913875594982042662165181580554809) (19937469131617878332108415876583506250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((12299176913875594982042662165181580554809 : Int) * 3189995061058860533137346540253361 + (3456919375470907144516000000000000 : Int) * 19937469131617878332108415876583506250000) * (19937469131617878332108415876583506250000 : Int) = (33904923010568764635267662165181580554809 : Int) * 19937469131617878332108415876583506250000 * 3189995061058860533137346540253361 := rfl
  have hBridge21 : ((q11EdgeS004G038082P05U ^ 2) + (q11EdgeS004G038082Y ^ 2)) = N3.frac (33904923010568764635267662165181580554809) (19937469131617878332108415876583506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G038082P05LogArgument = N3.frac (33904923010568764635267662165181580554809) (19937469131617878332108415876583506250000) := rfl
  have hInt23 : (19937469131617878332108415876583506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (19937469131617878332108415876583506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33904923010568764635267662165181580554809 : Int) * 19937469131617878332108415876583506250000 = (33904923010568764635267662165181580554809 : Int) * 19937469131617878332108415876583506250000 := rfl
  have hBridge26 : ((q11EdgeS004G038082P05U ^ 2) + (q11EdgeS004G038082Y ^ 2)) = q11EdgeS004G038082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G038082P05AtanArgument_exact : q11EdgeS004G038082P05U / q11EdgeS004G038082Y = q11EdgeS004G038082P05AtanArgument := by
  have hBridge1 : q11EdgeS004G038082P05U = N3.frac (110901654243187892053) (141200103157249422500) := rfl
  have hBridge2 : q11EdgeS004G038082Y = N3.frac (58795572754000000) (56480041262899769) := rfl
  have hInt3 : (141200103157249422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (56480041262899769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (146988931885000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (58795572754000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (110901654243187892053 : Int) * 56480041262899769 * (146988931885000000000 : Int) = (110901654243187892053 : Int) * 141200103157249422500 * (58795572754000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G038082P05U / q11EdgeS004G038082Y) = N3.frac (110901654243187892053) (146988931885000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G038082P05AtanArgument = N3.frac (110901654243187892053) (146988931885000000000) := rfl
  have hInt10 : (146988931885000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (146988931885000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (110901654243187892053 : Int) * 146988931885000000000 = (110901654243187892053 : Int) * 146988931885000000000 := rfl
  have hBridge13 : (q11EdgeS004G038082P05U / q11EdgeS004G038082Y) = q11EdgeS004G038082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G038082P05LogK : Int := 1
def q11EdgeS004G038082P05LogDown : Rat := ((934894415205 : Rat) / 1099511627776)
def q11EdgeS004G038082P05LogUp : Rat := ((467447207603 : Rat) / 549755813888)
def q11EdgeS004G038082P05LogY : Rat := ((-164617212571 : Rat) / 2034406042981)
theorem q11EdgeS004G038082P05LogK_exact : logRed q11EdgeS004G038082P05LogArgument = q11EdgeS004G038082P05LogK := by
  have hBridge1 : q11EdgeS004G038082P05LogArgument = N3.frac (33904923010568764635267662165181580554809) (19937469131617878332108415876583506250000) := rfl
  have hInt2 : (19937469131617878332108415876583506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1014220822985437198604749469586854891911 : Int) * 33904923010568764635267662165181580554809 + (1724746440585285541292082830885533916097 : Int) * 19937469131617878332108415876583506250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G038082P05LogArgument.num = (33904923010568764635267662165181580554809 : Int) ∧ q11EdgeS004G038082P05LogArgument.den = (19937469131617878332108415876583506250000 : Nat) := N3.canonical hInt2 (-1014220822985437198604749469586854891911) (1724746440585285541292082830885533916097) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 33904923010568764635267662165181580554809 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (33904923010568764635267662165181580554809 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 33904923010568764635267662165181580554809 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 133 ≤ 19937469131617878332108415876583506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (19937469131617878332108415876583506250000 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 19937469131617878332108415876583506250000 = 133 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (19937469131617878332108415876583506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (39874938263235756664216831753167012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33904923010568764635267662165181580554809 : Int) * 1 * (39874938263235756664216831753167012500000 : Int) = (33904923010568764635267662165181580554809 : Int) * 19937469131617878332108415876583506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G038082P05LogArgument / pow2z (1 : Int)) = N3.frac (33904923010568764635267662165181580554809) (39874938263235756664216831753167012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (39874938263235756664216831753167012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39874938263235756664216831753167012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (33904923010568764635267662165181580554809 : Int) * 3 ≤ (4 : Int) * 39874938263235756664216831753167012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57784984021236732751064340517123308335573 rfl
  have hBridge42 : (q11EdgeS004G038082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (39874938263235756664216831753167012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39874938263235756664216831753167012499999 rfl
  have hInt45 : (2 : Int) * 39874938263235756664216831753167012500000 ≤ (33904923010568764635267662165181580554809 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21964892505234780577369322989210716664427 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G038082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 133 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G038082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G038082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 33904923010568764635267662165181580554809 : Int) - (Nat.log2 19937469131617878332108415876583506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G038082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G038082P05LogDown_exact : rdn (q11EdgeS004G038082P05LogArgument / pow2z q11EdgeS004G038082P05LogK) = q11EdgeS004G038082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G038082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G038082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G038082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P05LogArgument = N3.frac (33904923010568764635267662165181580554809) (19937469131617878332108415876583506250000) := rfl
  have hInt10 : (19937469131617878332108415876583506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (39874938263235756664216831753167012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33904923010568764635267662165181580554809 : Int) * 1 * (39874938263235756664216831753167012500000 : Int) = (33904923010568764635267662165181580554809 : Int) * 19937469131617878332108415876583506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082P05LogArgument / pow2z q11EdgeS004G038082P05LogK) = N3.frac (33904923010568764635267662165181580554809) (39874938263235756664216831753167012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (39874938263235756664216831753167012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (934894415205 : Int) * 39874938263235756664216831753167012500000 ≤ (33904923010568764635267662165181580554809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27149778065893693497899168546087712274784 rfl
  have hInt18 : (33904923010568764635267662165181580554809 : Int) * 1099511627776 < ((934894415205 : Int)+1) * 39874938263235756664216831753167012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12725160197342063166317663207079300225215 rfl
  have hBridge19 : (rdn (q11EdgeS004G038082P05LogArgument / pow2z q11EdgeS004G038082P05LogK)) = N3.frac (934894415205) 1099511627776 := root129_rdn_cert (934894415205 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G038082P05LogDown = N3.frac (934894415205) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (934894415205 : Int) * 1099511627776 = (934894415205 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G038082P05LogArgument / pow2z q11EdgeS004G038082P05LogK)) = q11EdgeS004G038082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G038082P05LogUp_exact : rup (q11EdgeS004G038082P05LogArgument / pow2z q11EdgeS004G038082P05LogK) = q11EdgeS004G038082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G038082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G038082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G038082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P05LogArgument = N3.frac (33904923010568764635267662165181580554809) (19937469131617878332108415876583506250000) := rfl
  have hInt10 : (19937469131617878332108415876583506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (39874938263235756664216831753167012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33904923010568764635267662165181580554809 : Int) * 1 * (39874938263235756664216831753167012500000 : Int) = (33904923010568764635267662165181580554809 : Int) * 19937469131617878332108415876583506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082P05LogArgument / pow2z q11EdgeS004G038082P05LogK) = N3.frac (33904923010568764635267662165181580554809) (39874938263235756664216831753167012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (39874938263235756664216831753167012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((934894415206 : Int)-1) * 39874938263235756664216831753167012500000 < (33904923010568764635267662165181580554809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27149778065893693497899168546087712274783 rfl
  have hInt18 : (33904923010568764635267662165181580554809 : Int) * 1099511627776 ≤ (934894415206 : Int) * 39874938263235756664216831753167012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12725160197342063166317663207079300225216 rfl
  have hBridge19 : (rup (q11EdgeS004G038082P05LogArgument / pow2z q11EdgeS004G038082P05LogK)) = N3.frac (934894415206) 1099511627776 := root129_rup_cert (934894415206 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G038082P05LogUp = N3.frac (467447207603) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (934894415206 : Int) * 549755813888 = (467447207603 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G038082P05LogArgument / pow2z q11EdgeS004G038082P05LogK)) = q11EdgeS004G038082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G038082P05LogY_exact : logCoordinate q11EdgeS004G038082P05LogDown = q11EdgeS004G038082P05LogY := by
  have hBridge1 : q11EdgeS004G038082P05LogDown = N3.frac (934894415205) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((934894415205 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-164617212571 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G038082P05LogDown - (1 : Rat)) = N3.frac (-164617212571) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((934894415205 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2034406042981 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G038082P05LogDown + (1 : Rat)) = N3.frac (2034406042981) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2034406042981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2034406042981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-164617212571 : Int) * 1099511627776 * (2034406042981 : Int) = (-164617212571 : Int) * 1099511627776 * (2034406042981 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G038082P05LogDown - (1 : Rat)) / (q11EdgeS004G038082P05LogDown + (1 : Rat))) = N3.frac (-164617212571) (2034406042981) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G038082P05LogDown = ((q11EdgeS004G038082P05LogDown - (1 : Rat)) / (q11EdgeS004G038082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G038082P05LogDown = N3.frac (-164617212571) (2034406042981) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G038082P05LogY = N3.frac (-164617212571) (2034406042981) := rfl
  have hInt23 : (2034406042981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2034406042981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-164617212571 : Int) * 2034406042981 = (-164617212571 : Int) * 2034406042981 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G038082P05LogDown = q11EdgeS004G038082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G038082P05LogH0 : Rat := ((602465410991462864940002291501896559862009634661020172180245954196681328916071535559421293762778977470331513815726276891412884 : Rat) / 601148227437001986141689584895379859222234325313706502771551245064700505636294546986773558547324898927347415086609019712461495)
def q11EdgeS004G038082P05LogH1 : Rat := ((48606663686042977271725170398239676043848560367199442342796283654514585691336431998065452565568792229 : Rat) / 145246707513575631841534539928244086355587163703479277076481514836150752974272484294341517282846785295)
def q11EdgeS004G038082P05LogH2 : Rat := ((7051763426712928809374415928368101272997910979082364193539081110029668678304 : Rat) / 35093850535798229209633819230103828601214252525087669805571698184887329421095)
def q11EdgeS004G038082P05LogH3 : Rat := ((1704525732024148484944686940186141596375979573647359 : Rat) / 11870903741066687548235438236011754662277363698948453)
def q11EdgeS004G038082P05LogH4 : Rat := ((45770776864965526816900340 : Rat) / 409741986824043431517269739)
def q11EdgeS004G038082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G038082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G038082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G038082P05LogP1 : Rat := ((27098826674645800430041 : Rat) / 4138807947717610419366361)
def q11EdgeS004G038082P05LogP2 : Rat := ((734346407142494770115768501622709140535261681 : Rat) / 17129731228090458222561959936524898502564738382321)
def q11EdgeS004G038082P05LogP3 : Rat := ((19899926006303342620850371936288839475383711647942012492514268558921 : Rat) / 70896667749087331736633978242633997174170207121389231930447875120984503881)
def q11EdgeS004G038082P05LogP4 : Rat := ((539264645683090693921915905931165965953602421977167123153114578610384644387433747146945761 : Rat) / 293427691946617438063706141269179972435529623643392478942386898658890410049035321806750539965347041)
def q11EdgeS004G038082P05LogP5 : Rat := ((14613439165130354387300431889169133483029442242423239864623458006640569457481326921127252756741922543273502006201 : Rat) / 1214440863509094921498362797768444160044917828916578793477881303161011122497564741387421330398636159449186697144664686287801)
def q11EdgeS004G038082P05LogP6 : Rat := ((396007055056348103454869045405078076110475232219845012816579612474976656548169675216516062143129334268490731783531312232958682048684241 : Rat) / 5026337497924479785233172281016458315075332958903104223445539470999392646899300727987768164487172393146192842266076829217385124648655929331704062161)
theorem q11EdgeS004G038082P05LogH6_exact : hsum (q11EdgeS004G038082P05LogY ^ 2) 6 0 = q11EdgeS004G038082P05LogH6 := by
  have hBridge1 : q11EdgeS004G038082P05LogY = N3.frac (-164617212571) (2034406042981) := rfl
  have hInt2 : (2034406042981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2034406042981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4138807947717610419366361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-164617212571 : Int) * (-164617212571 : Int) * (4138807947717610419366361 : Int) = (27098826674645800430041 : Int) * 2034406042981 * 2034406042981 := rfl
  have hBridge6 : (q11EdgeS004G038082P05LogY * q11EdgeS004G038082P05LogY) = N3.frac (27098826674645800430041) (4138807947717610419366361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P05LogY ^ 2) = (q11EdgeS004G038082P05LogY * q11EdgeS004G038082P05LogY) := pow_two q11EdgeS004G038082P05LogY
  have hBridge8 : (q11EdgeS004G038082P05LogY ^ 2) = N3.frac (27098826674645800430041) (4138807947717610419366361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G038082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G038082P05LogH5_exact : hsum (q11EdgeS004G038082P05LogY ^ 2) 5 1 = q11EdgeS004G038082P05LogH5 := by
  have hBridge1 : q11EdgeS004G038082P05LogY = N3.frac (-164617212571) (2034406042981) := rfl
  have hInt2 : (2034406042981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2034406042981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4138807947717610419366361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-164617212571 : Int) * (-164617212571 : Int) * (4138807947717610419366361 : Int) = (27098826674645800430041 : Int) * 2034406042981 * 2034406042981 := rfl
  have hBridge6 : (q11EdgeS004G038082P05LogY * q11EdgeS004G038082P05LogY) = N3.frac (27098826674645800430041) (4138807947717610419366361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P05LogY ^ 2) = (q11EdgeS004G038082P05LogY * q11EdgeS004G038082P05LogY) := pow_two q11EdgeS004G038082P05LogY
  have hBridge8 : (q11EdgeS004G038082P05LogY ^ 2) = N3.frac (27098826674645800430041) (4138807947717610419366361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4138807947717610419366361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27098826674645800430041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4138807947717610419366361 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G038082P05LogY ^ 2) * q11EdgeS004G038082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G038082P05LogY ^ 2) * q11EdgeS004G038082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G038082P05LogY ^ 2) * q11EdgeS004G038082P05LogH6)) = q11EdgeS004G038082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082P05LogY ^ 2) 5 0 q11EdgeS004G038082P05LogH6 q11EdgeS004G038082P05LogH5 q11EdgeS004G038082P05LogH6_exact hBridge32
theorem q11EdgeS004G038082P05LogH4_exact : hsum (q11EdgeS004G038082P05LogY ^ 2) 4 2 = q11EdgeS004G038082P05LogH4 := by
  have hBridge1 : q11EdgeS004G038082P05LogY = N3.frac (-164617212571) (2034406042981) := rfl
  have hInt2 : (2034406042981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2034406042981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4138807947717610419366361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-164617212571 : Int) * (-164617212571 : Int) * (4138807947717610419366361 : Int) = (27098826674645800430041 : Int) * 2034406042981 * 2034406042981 := rfl
  have hBridge6 : (q11EdgeS004G038082P05LogY * q11EdgeS004G038082P05LogY) = N3.frac (27098826674645800430041) (4138807947717610419366361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P05LogY ^ 2) = (q11EdgeS004G038082P05LogY * q11EdgeS004G038082P05LogY) := pow_two q11EdgeS004G038082P05LogY
  have hBridge8 : (q11EdgeS004G038082P05LogY ^ 2) = N3.frac (27098826674645800430041) (4138807947717610419366361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P05LogH4 = N3.frac (45770776864965526816900340) (409741986824043431517269739) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4138807947717610419366361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (45526887424893714613029971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27098826674645800430041 : Int) * (1 : Int) * (45526887424893714613029971 : Int) = (27098826674645800430041 : Int) * 4138807947717610419366361 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G038082P05LogY ^ 2) * q11EdgeS004G038082P05LogH5) = N3.frac (27098826674645800430041) (45526887424893714613029971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45526887424893714613029971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (409741986824043431517269739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 45526887424893714613029971 + (27098826674645800430041 : Int) * 9) * (409741986824043431517269739 : Int) = (45770776864965526816900340 : Int) * 9 * 45526887424893714613029971 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G038082P05LogY ^ 2) * q11EdgeS004G038082P05LogH5)) = N3.frac (45770776864965526816900340) (409741986824043431517269739) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (409741986824043431517269739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (409741986824043431517269739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (45770776864965526816900340 : Int) * 409741986824043431517269739 = (45770776864965526816900340 : Int) * 409741986824043431517269739 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G038082P05LogY ^ 2) * q11EdgeS004G038082P05LogH5)) = q11EdgeS004G038082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082P05LogY ^ 2) 4 1 q11EdgeS004G038082P05LogH5 q11EdgeS004G038082P05LogH4 q11EdgeS004G038082P05LogH5_exact hBridge32
theorem q11EdgeS004G038082P05LogH3_exact : hsum (q11EdgeS004G038082P05LogY ^ 2) 3 3 = q11EdgeS004G038082P05LogH3 := by
  have hBridge1 : q11EdgeS004G038082P05LogY = N3.frac (-164617212571) (2034406042981) := rfl
  have hInt2 : (2034406042981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2034406042981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4138807947717610419366361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-164617212571 : Int) * (-164617212571 : Int) * (4138807947717610419366361 : Int) = (27098826674645800430041 : Int) * 2034406042981 * 2034406042981 := rfl
  have hBridge6 : (q11EdgeS004G038082P05LogY * q11EdgeS004G038082P05LogY) = N3.frac (27098826674645800430041) (4138807947717610419366361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P05LogY ^ 2) = (q11EdgeS004G038082P05LogY * q11EdgeS004G038082P05LogY) := pow_two q11EdgeS004G038082P05LogY
  have hBridge8 : (q11EdgeS004G038082P05LogY ^ 2) = N3.frac (27098826674645800430041) (4138807947717610419366361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P05LogH3 = N3.frac (1704525732024148484944686940186141596375979573647359) (11870903741066687548235438236011754662277363698948453) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082P05LogH4 = N3.frac (45770776864965526816900340) (409741986824043431517269739) := rfl
  have hInt19 : (4138807947717610419366361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (409741986824043431517269739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1695843391580955364033634033715964951753909099849779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27098826674645800430041 : Int) * (45770776864965526816900340 : Int) * (1695843391580955364033634033715964951753909099849779 : Int) = (1240334349027588701578986638596663517438639113940 : Int) * 4138807947717610419366361 * 409741986824043431517269739 := rfl
  have hBridge23 : ((q11EdgeS004G038082P05LogY ^ 2) * q11EdgeS004G038082P05LogH4) = N3.frac (1240334349027588701578986638596663517438639113940) (1695843391580955364033634033715964951753909099849779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1695843391580955364033634033715964951753909099849779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11870903741066687548235438236011754662277363698948453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1695843391580955364033634033715964951753909099849779 + (1240334349027588701578986638596663517438639113940 : Int) * 7) * (11870903741066687548235438236011754662277363698948453 : Int) = (1704525732024148484944686940186141596375979573647359 : Int) * 7 * 1695843391580955364033634033715964951753909099849779 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G038082P05LogY ^ 2) * q11EdgeS004G038082P05LogH4)) = N3.frac (1704525732024148484944686940186141596375979573647359) (11870903741066687548235438236011754662277363698948453) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11870903741066687548235438236011754662277363698948453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11870903741066687548235438236011754662277363698948453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1704525732024148484944686940186141596375979573647359 : Int) * 11870903741066687548235438236011754662277363698948453 = (1704525732024148484944686940186141596375979573647359 : Int) * 11870903741066687548235438236011754662277363698948453 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G038082P05LogY ^ 2) * q11EdgeS004G038082P05LogH4)) = q11EdgeS004G038082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082P05LogY ^ 2) 3 2 q11EdgeS004G038082P05LogH4 q11EdgeS004G038082P05LogH3 q11EdgeS004G038082P05LogH4_exact hBridge32
theorem q11EdgeS004G038082P05LogH2_exact : hsum (q11EdgeS004G038082P05LogY ^ 2) 2 4 = q11EdgeS004G038082P05LogH2 := by
  have hBridge1 : q11EdgeS004G038082P05LogY = N3.frac (-164617212571) (2034406042981) := rfl
  have hInt2 : (2034406042981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2034406042981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4138807947717610419366361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-164617212571 : Int) * (-164617212571 : Int) * (4138807947717610419366361 : Int) = (27098826674645800430041 : Int) * 2034406042981 * 2034406042981 := rfl
  have hBridge6 : (q11EdgeS004G038082P05LogY * q11EdgeS004G038082P05LogY) = N3.frac (27098826674645800430041) (4138807947717610419366361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P05LogY ^ 2) = (q11EdgeS004G038082P05LogY * q11EdgeS004G038082P05LogY) := pow_two q11EdgeS004G038082P05LogY
  have hBridge8 : (q11EdgeS004G038082P05LogY ^ 2) = N3.frac (27098826674645800430041) (4138807947717610419366361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P05LogH2 = N3.frac (7051763426712928809374415928368101272997910979082364193539081110029668678304) (35093850535798229209633819230103828601214252525087669805571698184887329421095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082P05LogH3 = N3.frac (1704525732024148484944686940186141596375979573647359) (11870903741066687548235438236011754662277363698948453) := rfl
  have hInt19 : (4138807947717610419366361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11870903741066687548235438236011754662277363698948453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7018770107159645841926763846020765720242850505017533961114339636977465884219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27098826674645800430041 : Int) * (1704525732024148484944686940186141596375979573647359 : Int) * (7018770107159645841926763846020765720242850505017533961114339636977465884219 : Int) = (6598663910656593489530416469467110551012094812966046484948294610440558817 : Int) * 4138807947717610419366361 * 11870903741066687548235438236011754662277363698948453 := rfl
  have hBridge23 : ((q11EdgeS004G038082P05LogY ^ 2) * q11EdgeS004G038082P05LogH3) = N3.frac (6598663910656593489530416469467110551012094812966046484948294610440558817) (7018770107159645841926763846020765720242850505017533961114339636977465884219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7018770107159645841926763846020765720242850505017533961114339636977465884219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (35093850535798229209633819230103828601214252525087669805571698184887329421095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7018770107159645841926763846020765720242850505017533961114339636977465884219 + (6598663910656593489530416469467110551012094812966046484948294610440558817 : Int) * 5) * (35093850535798229209633819230103828601214252525087669805571698184887329421095 : Int) = (7051763426712928809374415928368101272997910979082364193539081110029668678304 : Int) * 5 * 7018770107159645841926763846020765720242850505017533961114339636977465884219 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G038082P05LogY ^ 2) * q11EdgeS004G038082P05LogH3)) = N3.frac (7051763426712928809374415928368101272997910979082364193539081110029668678304) (35093850535798229209633819230103828601214252525087669805571698184887329421095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35093850535798229209633819230103828601214252525087669805571698184887329421095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35093850535798229209633819230103828601214252525087669805571698184887329421095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7051763426712928809374415928368101272997910979082364193539081110029668678304 : Int) * 35093850535798229209633819230103828601214252525087669805571698184887329421095 = (7051763426712928809374415928368101272997910979082364193539081110029668678304 : Int) * 35093850535798229209633819230103828601214252525087669805571698184887329421095 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G038082P05LogY ^ 2) * q11EdgeS004G038082P05LogH3)) = q11EdgeS004G038082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082P05LogY ^ 2) 2 3 q11EdgeS004G038082P05LogH3 q11EdgeS004G038082P05LogH2 q11EdgeS004G038082P05LogH3_exact hBridge32
theorem q11EdgeS004G038082P05LogH1_exact : hsum (q11EdgeS004G038082P05LogY ^ 2) 1 5 = q11EdgeS004G038082P05LogH1 := by
  have hBridge1 : q11EdgeS004G038082P05LogY = N3.frac (-164617212571) (2034406042981) := rfl
  have hInt2 : (2034406042981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2034406042981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4138807947717610419366361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-164617212571 : Int) * (-164617212571 : Int) * (4138807947717610419366361 : Int) = (27098826674645800430041 : Int) * 2034406042981 * 2034406042981 := rfl
  have hBridge6 : (q11EdgeS004G038082P05LogY * q11EdgeS004G038082P05LogY) = N3.frac (27098826674645800430041) (4138807947717610419366361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P05LogY ^ 2) = (q11EdgeS004G038082P05LogY * q11EdgeS004G038082P05LogY) := pow_two q11EdgeS004G038082P05LogY
  have hBridge8 : (q11EdgeS004G038082P05LogY ^ 2) = N3.frac (27098826674645800430041) (4138807947717610419366361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P05LogH1 = N3.frac (48606663686042977271725170398239676043848560367199442342796283654514585691336431998065452565568792229) (145246707513575631841534539928244086355587163703479277076481514836150752974272484294341517282846785295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082P05LogH2 = N3.frac (7051763426712928809374415928368101272997910979082364193539081110029668678304) (35093850535798229209633819230103828601214252525087669805571698184887329421095) := rfl
  have hInt19 : (4138807947717610419366361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (35093850535798229209633819230103828601214252525087669805571698184887329421095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (145246707513575631841534539928244086355587163703479277076481514836150752974272484294341517282846785295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27098826674645800430041 : Int) * (7051763426712928809374415928368101272997910979082364193539081110029668678304 : Int) * (145246707513575631841534539928244086355587163703479277076481514836150752974272484294341517282846785295 : Int) = (191094514851099991213657088824980591986172466039683317302445375797668033245603899951613471286530464 : Int) * 4138807947717610419366361 * 35093850535798229209633819230103828601214252525087669805571698184887329421095 := rfl
  have hBridge23 : ((q11EdgeS004G038082P05LogY ^ 2) * q11EdgeS004G038082P05LogH2) = N3.frac (191094514851099991213657088824980591986172466039683317302445375797668033245603899951613471286530464) (145246707513575631841534539928244086355587163703479277076481514836150752974272484294341517282846785295) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (145246707513575631841534539928244086355587163703479277076481514836150752974272484294341517282846785295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (145246707513575631841534539928244086355587163703479277076481514836150752974272484294341517282846785295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 145246707513575631841534539928244086355587163703479277076481514836150752974272484294341517282846785295 + (191094514851099991213657088824980591986172466039683317302445375797668033245603899951613471286530464 : Int) * 3) * (145246707513575631841534539928244086355587163703479277076481514836150752974272484294341517282846785295 : Int) = (48606663686042977271725170398239676043848560367199442342796283654514585691336431998065452565568792229 : Int) * 3 * 145246707513575631841534539928244086355587163703479277076481514836150752974272484294341517282846785295 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G038082P05LogY ^ 2) * q11EdgeS004G038082P05LogH2)) = N3.frac (48606663686042977271725170398239676043848560367199442342796283654514585691336431998065452565568792229) (145246707513575631841534539928244086355587163703479277076481514836150752974272484294341517282846785295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (145246707513575631841534539928244086355587163703479277076481514836150752974272484294341517282846785295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (145246707513575631841534539928244086355587163703479277076481514836150752974272484294341517282846785295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48606663686042977271725170398239676043848560367199442342796283654514585691336431998065452565568792229 : Int) * 145246707513575631841534539928244086355587163703479277076481514836150752974272484294341517282846785295 = (48606663686042977271725170398239676043848560367199442342796283654514585691336431998065452565568792229 : Int) * 145246707513575631841534539928244086355587163703479277076481514836150752974272484294341517282846785295 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G038082P05LogY ^ 2) * q11EdgeS004G038082P05LogH2)) = q11EdgeS004G038082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082P05LogY ^ 2) 1 4 q11EdgeS004G038082P05LogH2 q11EdgeS004G038082P05LogH1 q11EdgeS004G038082P05LogH2_exact hBridge32
theorem q11EdgeS004G038082P05LogH0_exact : hsum (q11EdgeS004G038082P05LogY ^ 2) 0 6 = q11EdgeS004G038082P05LogH0 := by
  have hBridge1 : q11EdgeS004G038082P05LogY = N3.frac (-164617212571) (2034406042981) := rfl
  have hInt2 : (2034406042981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2034406042981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4138807947717610419366361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-164617212571 : Int) * (-164617212571 : Int) * (4138807947717610419366361 : Int) = (27098826674645800430041 : Int) * 2034406042981 * 2034406042981 := rfl
  have hBridge6 : (q11EdgeS004G038082P05LogY * q11EdgeS004G038082P05LogY) = N3.frac (27098826674645800430041) (4138807947717610419366361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P05LogY ^ 2) = (q11EdgeS004G038082P05LogY * q11EdgeS004G038082P05LogY) := pow_two q11EdgeS004G038082P05LogY
  have hBridge8 : (q11EdgeS004G038082P05LogY ^ 2) = N3.frac (27098826674645800430041) (4138807947717610419366361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P05LogH0 = N3.frac (602465410991462864940002291501896559862009634661020172180245954196681328916071535559421293762778977470331513815726276891412884) (601148227437001986141689584895379859222234325313706502771551245064700505636294546986773558547324898927347415086609019712461495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082P05LogH1 = N3.frac (48606663686042977271725170398239676043848560367199442342796283654514585691336431998065452565568792229) (145246707513575631841534539928244086355587163703479277076481514836150752974272484294341517282846785295) := rfl
  have hInt19 : (4138807947717610419366361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (145246707513575631841534539928244086355587163703479277076481514836150752974272484294341517282846785295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (601148227437001986141689584895379859222234325313706502771551245064700505636294546986773558547324898927347415086609019712461495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27098826674645800430041 : Int) * (48606663686042977271725170398239676043848560367199442342796283654514585691336431998065452565568792229 : Int) * (601148227437001986141689584895379859222234325313706502771551245064700505636294546986773558547324898927347415086609019712461495 : Int) = (1317183554460878798312706606516700639775309347313669408694709131980823279776988572647735215454078542984098729117257178951389 : Int) * 4138807947717610419366361 * 145246707513575631841534539928244086355587163703479277076481514836150752974272484294341517282846785295 := rfl
  have hBridge23 : ((q11EdgeS004G038082P05LogY ^ 2) * q11EdgeS004G038082P05LogH1) = N3.frac (1317183554460878798312706606516700639775309347313669408694709131980823279776988572647735215454078542984098729117257178951389) (601148227437001986141689584895379859222234325313706502771551245064700505636294546986773558547324898927347415086609019712461495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (601148227437001986141689584895379859222234325313706502771551245064700505636294546986773558547324898927347415086609019712461495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (601148227437001986141689584895379859222234325313706502771551245064700505636294546986773558547324898927347415086609019712461495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 601148227437001986141689584895379859222234325313706502771551245064700505636294546986773558547324898927347415086609019712461495 + (1317183554460878798312706606516700639775309347313669408694709131980823279776988572647735215454078542984098729117257178951389 : Int) * 1) * (601148227437001986141689584895379859222234325313706502771551245064700505636294546986773558547324898927347415086609019712461495 : Int) = (602465410991462864940002291501896559862009634661020172180245954196681328916071535559421293762778977470331513815726276891412884 : Int) * 1 * 601148227437001986141689584895379859222234325313706502771551245064700505636294546986773558547324898927347415086609019712461495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G038082P05LogY ^ 2) * q11EdgeS004G038082P05LogH1)) = N3.frac (602465410991462864940002291501896559862009634661020172180245954196681328916071535559421293762778977470331513815726276891412884) (601148227437001986141689584895379859222234325313706502771551245064700505636294546986773558547324898927347415086609019712461495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (601148227437001986141689584895379859222234325313706502771551245064700505636294546986773558547324898927347415086609019712461495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (601148227437001986141689584895379859222234325313706502771551245064700505636294546986773558547324898927347415086609019712461495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (602465410991462864940002291501896559862009634661020172180245954196681328916071535559421293762778977470331513815726276891412884 : Int) * 601148227437001986141689584895379859222234325313706502771551245064700505636294546986773558547324898927347415086609019712461495 = (602465410991462864940002291501896559862009634661020172180245954196681328916071535559421293762778977470331513815726276891412884 : Int) * 601148227437001986141689584895379859222234325313706502771551245064700505636294546986773558547324898927347415086609019712461495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G038082P05LogY ^ 2) * q11EdgeS004G038082P05LogH1)) = q11EdgeS004G038082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082P05LogY ^ 2) 0 5 q11EdgeS004G038082P05LogH1 q11EdgeS004G038082P05LogH0 q11EdgeS004G038082P05LogH1_exact hBridge32
theorem q11EdgeS004G038082P05LogP0_exact : (q11EdgeS004G038082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G038082P05LogP0 := by
  have hBridge1 : q11EdgeS004G038082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G038082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G038082P05LogP1_exact : (q11EdgeS004G038082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G038082P05LogP1 := by
  have hBridge1 : q11EdgeS004G038082P05LogP1 = N3.frac (27098826674645800430041) (4138807947717610419366361) := rfl
  have hBridge2 : q11EdgeS004G038082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G038082P05LogY = N3.frac (-164617212571) (2034406042981) := rfl
  have hInt4 : (2034406042981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2034406042981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4138807947717610419366361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-164617212571 : Int) * (-164617212571 : Int) * (4138807947717610419366361 : Int) = (27098826674645800430041 : Int) * 2034406042981 * 2034406042981 := rfl
  have hBridge8 : (q11EdgeS004G038082P05LogY * q11EdgeS004G038082P05LogY) = N3.frac (27098826674645800430041) (4138807947717610419366361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P05LogY ^ 2) = (q11EdgeS004G038082P05LogY * q11EdgeS004G038082P05LogY) := pow_two q11EdgeS004G038082P05LogY
  have hBridge10 : (q11EdgeS004G038082P05LogY ^ 2) = N3.frac (27098826674645800430041) (4138807947717610419366361) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4138807947717610419366361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4138807947717610419366361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (27098826674645800430041 : Int) * (4138807947717610419366361 : Int) = (27098826674645800430041 : Int) * 1 * 4138807947717610419366361 := rfl
  have hBridge15 : (q11EdgeS004G038082P05LogP0 * (q11EdgeS004G038082P05LogY ^ 2)) = N3.frac (27098826674645800430041) (4138807947717610419366361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4138807947717610419366361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4138807947717610419366361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27098826674645800430041 : Int) * 4138807947717610419366361 = (27098826674645800430041 : Int) * 4138807947717610419366361 := rfl
  have hBridge19 : (q11EdgeS004G038082P05LogP0 * (q11EdgeS004G038082P05LogY ^ 2)) = q11EdgeS004G038082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P05LogY ^ 2) 0 q11EdgeS004G038082P05LogP0 q11EdgeS004G038082P05LogP1 q11EdgeS004G038082P05LogP0_exact hBridge19
theorem q11EdgeS004G038082P05LogP2_exact : (q11EdgeS004G038082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G038082P05LogP2 := by
  have hBridge1 : q11EdgeS004G038082P05LogP2 = N3.frac (734346407142494770115768501622709140535261681) (17129731228090458222561959936524898502564738382321) := rfl
  have hBridge2 : q11EdgeS004G038082P05LogP1 = N3.frac (27098826674645800430041) (4138807947717610419366361) := rfl
  have hBridge3 : q11EdgeS004G038082P05LogY = N3.frac (-164617212571) (2034406042981) := rfl
  have hInt4 : (2034406042981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2034406042981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4138807947717610419366361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-164617212571 : Int) * (-164617212571 : Int) * (4138807947717610419366361 : Int) = (27098826674645800430041 : Int) * 2034406042981 * 2034406042981 := rfl
  have hBridge8 : (q11EdgeS004G038082P05LogY * q11EdgeS004G038082P05LogY) = N3.frac (27098826674645800430041) (4138807947717610419366361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P05LogY ^ 2) = (q11EdgeS004G038082P05LogY * q11EdgeS004G038082P05LogY) := pow_two q11EdgeS004G038082P05LogY
  have hBridge10 : (q11EdgeS004G038082P05LogY ^ 2) = N3.frac (27098826674645800430041) (4138807947717610419366361) := hBridge9.trans hBridge8
  have hInt11 : (4138807947717610419366361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4138807947717610419366361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17129731228090458222561959936524898502564738382321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27098826674645800430041 : Int) * (27098826674645800430041 : Int) * (17129731228090458222561959936524898502564738382321 : Int) = (734346407142494770115768501622709140535261681 : Int) * 4138807947717610419366361 * 4138807947717610419366361 := rfl
  have hBridge15 : (q11EdgeS004G038082P05LogP1 * (q11EdgeS004G038082P05LogY ^ 2)) = N3.frac (734346407142494770115768501622709140535261681) (17129731228090458222561959936524898502564738382321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17129731228090458222561959936524898502564738382321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17129731228090458222561959936524898502564738382321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (734346407142494770115768501622709140535261681 : Int) * 17129731228090458222561959936524898502564738382321 = (734346407142494770115768501622709140535261681 : Int) * 17129731228090458222561959936524898502564738382321 := rfl
  have hBridge19 : (q11EdgeS004G038082P05LogP1 * (q11EdgeS004G038082P05LogY ^ 2)) = q11EdgeS004G038082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P05LogY ^ 2) 1 q11EdgeS004G038082P05LogP1 q11EdgeS004G038082P05LogP2 q11EdgeS004G038082P05LogP1_exact hBridge19
theorem q11EdgeS004G038082P05LogP3_exact : (q11EdgeS004G038082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G038082P05LogP3 := by
  have hBridge1 : q11EdgeS004G038082P05LogP3 = N3.frac (19899926006303342620850371936288839475383711647942012492514268558921) (70896667749087331736633978242633997174170207121389231930447875120984503881) := rfl
  have hBridge2 : q11EdgeS004G038082P05LogP2 = N3.frac (734346407142494770115768501622709140535261681) (17129731228090458222561959936524898502564738382321) := rfl
  have hBridge3 : q11EdgeS004G038082P05LogY = N3.frac (-164617212571) (2034406042981) := rfl
  have hInt4 : (2034406042981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2034406042981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4138807947717610419366361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-164617212571 : Int) * (-164617212571 : Int) * (4138807947717610419366361 : Int) = (27098826674645800430041 : Int) * 2034406042981 * 2034406042981 := rfl
  have hBridge8 : (q11EdgeS004G038082P05LogY * q11EdgeS004G038082P05LogY) = N3.frac (27098826674645800430041) (4138807947717610419366361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P05LogY ^ 2) = (q11EdgeS004G038082P05LogY * q11EdgeS004G038082P05LogY) := pow_two q11EdgeS004G038082P05LogY
  have hBridge10 : (q11EdgeS004G038082P05LogY ^ 2) = N3.frac (27098826674645800430041) (4138807947717610419366361) := hBridge9.trans hBridge8
  have hInt11 : (17129731228090458222561959936524898502564738382321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4138807947717610419366361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (70896667749087331736633978242633997174170207121389231930447875120984503881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (734346407142494770115768501622709140535261681 : Int) * (27098826674645800430041 : Int) * (70896667749087331736633978242633997174170207121389231930447875120984503881 : Int) = (19899926006303342620850371936288839475383711647942012492514268558921 : Int) * 17129731228090458222561959936524898502564738382321 * 4138807947717610419366361 := rfl
  have hBridge15 : (q11EdgeS004G038082P05LogP2 * (q11EdgeS004G038082P05LogY ^ 2)) = N3.frac (19899926006303342620850371936288839475383711647942012492514268558921) (70896667749087331736633978242633997174170207121389231930447875120984503881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (70896667749087331736633978242633997174170207121389231930447875120984503881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (70896667749087331736633978242633997174170207121389231930447875120984503881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19899926006303342620850371936288839475383711647942012492514268558921 : Int) * 70896667749087331736633978242633997174170207121389231930447875120984503881 = (19899926006303342620850371936288839475383711647942012492514268558921 : Int) * 70896667749087331736633978242633997174170207121389231930447875120984503881 := rfl
  have hBridge19 : (q11EdgeS004G038082P05LogP2 * (q11EdgeS004G038082P05LogY ^ 2)) = q11EdgeS004G038082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P05LogY ^ 2) 2 q11EdgeS004G038082P05LogP2 q11EdgeS004G038082P05LogP3 q11EdgeS004G038082P05LogP2_exact hBridge19
theorem q11EdgeS004G038082P05LogP4_exact : (q11EdgeS004G038082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G038082P05LogP4 := by
  have hBridge1 : q11EdgeS004G038082P05LogP4 = N3.frac (539264645683090693921915905931165965953602421977167123153114578610384644387433747146945761) (293427691946617438063706141269179972435529623643392478942386898658890410049035321806750539965347041) := rfl
  have hBridge2 : q11EdgeS004G038082P05LogP3 = N3.frac (19899926006303342620850371936288839475383711647942012492514268558921) (70896667749087331736633978242633997174170207121389231930447875120984503881) := rfl
  have hBridge3 : q11EdgeS004G038082P05LogY = N3.frac (-164617212571) (2034406042981) := rfl
  have hInt4 : (2034406042981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2034406042981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4138807947717610419366361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-164617212571 : Int) * (-164617212571 : Int) * (4138807947717610419366361 : Int) = (27098826674645800430041 : Int) * 2034406042981 * 2034406042981 := rfl
  have hBridge8 : (q11EdgeS004G038082P05LogY * q11EdgeS004G038082P05LogY) = N3.frac (27098826674645800430041) (4138807947717610419366361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P05LogY ^ 2) = (q11EdgeS004G038082P05LogY * q11EdgeS004G038082P05LogY) := pow_two q11EdgeS004G038082P05LogY
  have hBridge10 : (q11EdgeS004G038082P05LogY ^ 2) = N3.frac (27098826674645800430041) (4138807947717610419366361) := hBridge9.trans hBridge8
  have hInt11 : (70896667749087331736633978242633997174170207121389231930447875120984503881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4138807947717610419366361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (293427691946617438063706141269179972435529623643392478942386898658890410049035321806750539965347041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19899926006303342620850371936288839475383711647942012492514268558921 : Int) * (27098826674645800430041 : Int) * (293427691946617438063706141269179972435529623643392478942386898658890410049035321806750539965347041 : Int) = (539264645683090693921915905931165965953602421977167123153114578610384644387433747146945761 : Int) * 70896667749087331736633978242633997174170207121389231930447875120984503881 * 4138807947717610419366361 := rfl
  have hBridge15 : (q11EdgeS004G038082P05LogP3 * (q11EdgeS004G038082P05LogY ^ 2)) = N3.frac (539264645683090693921915905931165965953602421977167123153114578610384644387433747146945761) (293427691946617438063706141269179972435529623643392478942386898658890410049035321806750539965347041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (293427691946617438063706141269179972435529623643392478942386898658890410049035321806750539965347041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (293427691946617438063706141269179972435529623643392478942386898658890410049035321806750539965347041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (539264645683090693921915905931165965953602421977167123153114578610384644387433747146945761 : Int) * 293427691946617438063706141269179972435529623643392478942386898658890410049035321806750539965347041 = (539264645683090693921915905931165965953602421977167123153114578610384644387433747146945761 : Int) * 293427691946617438063706141269179972435529623643392478942386898658890410049035321806750539965347041 := rfl
  have hBridge19 : (q11EdgeS004G038082P05LogP3 * (q11EdgeS004G038082P05LogY ^ 2)) = q11EdgeS004G038082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P05LogY ^ 2) 3 q11EdgeS004G038082P05LogP3 q11EdgeS004G038082P05LogP4 q11EdgeS004G038082P05LogP3_exact hBridge19
theorem q11EdgeS004G038082P05LogP5_exact : (q11EdgeS004G038082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G038082P05LogP5 := by
  have hBridge1 : q11EdgeS004G038082P05LogP5 = N3.frac (14613439165130354387300431889169133483029442242423239864623458006640569457481326921127252756741922543273502006201) (1214440863509094921498362797768444160044917828916578793477881303161011122497564741387421330398636159449186697144664686287801) := rfl
  have hBridge2 : q11EdgeS004G038082P05LogP4 = N3.frac (539264645683090693921915905931165965953602421977167123153114578610384644387433747146945761) (293427691946617438063706141269179972435529623643392478942386898658890410049035321806750539965347041) := rfl
  have hBridge3 : q11EdgeS004G038082P05LogY = N3.frac (-164617212571) (2034406042981) := rfl
  have hInt4 : (2034406042981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2034406042981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4138807947717610419366361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-164617212571 : Int) * (-164617212571 : Int) * (4138807947717610419366361 : Int) = (27098826674645800430041 : Int) * 2034406042981 * 2034406042981 := rfl
  have hBridge8 : (q11EdgeS004G038082P05LogY * q11EdgeS004G038082P05LogY) = N3.frac (27098826674645800430041) (4138807947717610419366361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P05LogY ^ 2) = (q11EdgeS004G038082P05LogY * q11EdgeS004G038082P05LogY) := pow_two q11EdgeS004G038082P05LogY
  have hBridge10 : (q11EdgeS004G038082P05LogY ^ 2) = N3.frac (27098826674645800430041) (4138807947717610419366361) := hBridge9.trans hBridge8
  have hInt11 : (293427691946617438063706141269179972435529623643392478942386898658890410049035321806750539965347041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4138807947717610419366361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1214440863509094921498362797768444160044917828916578793477881303161011122497564741387421330398636159449186697144664686287801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (539264645683090693921915905931165965953602421977167123153114578610384644387433747146945761 : Int) * (27098826674645800430041 : Int) * (1214440863509094921498362797768444160044917828916578793477881303161011122497564741387421330398636159449186697144664686287801 : Int) = (14613439165130354387300431889169133483029442242423239864623458006640569457481326921127252756741922543273502006201 : Int) * 293427691946617438063706141269179972435529623643392478942386898658890410049035321806750539965347041 * 4138807947717610419366361 := rfl
  have hBridge15 : (q11EdgeS004G038082P05LogP4 * (q11EdgeS004G038082P05LogY ^ 2)) = N3.frac (14613439165130354387300431889169133483029442242423239864623458006640569457481326921127252756741922543273502006201) (1214440863509094921498362797768444160044917828916578793477881303161011122497564741387421330398636159449186697144664686287801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1214440863509094921498362797768444160044917828916578793477881303161011122497564741387421330398636159449186697144664686287801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1214440863509094921498362797768444160044917828916578793477881303161011122497564741387421330398636159449186697144664686287801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14613439165130354387300431889169133483029442242423239864623458006640569457481326921127252756741922543273502006201 : Int) * 1214440863509094921498362797768444160044917828916578793477881303161011122497564741387421330398636159449186697144664686287801 = (14613439165130354387300431889169133483029442242423239864623458006640569457481326921127252756741922543273502006201 : Int) * 1214440863509094921498362797768444160044917828916578793477881303161011122497564741387421330398636159449186697144664686287801 := rfl
  have hBridge19 : (q11EdgeS004G038082P05LogP4 * (q11EdgeS004G038082P05LogY ^ 2)) = q11EdgeS004G038082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P05LogY ^ 2) 4 q11EdgeS004G038082P05LogP4 q11EdgeS004G038082P05LogP5 q11EdgeS004G038082P05LogP4_exact hBridge19
theorem q11EdgeS004G038082P05LogP6_exact : (q11EdgeS004G038082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G038082P05LogP6 := by
  have hBridge1 : q11EdgeS004G038082P05LogP6 = N3.frac (396007055056348103454869045405078076110475232219845012816579612474976656548169675216516062143129334268490731783531312232958682048684241) (5026337497924479785233172281016458315075332958903104223445539470999392646899300727987768164487172393146192842266076829217385124648655929331704062161) := rfl
  have hBridge2 : q11EdgeS004G038082P05LogP5 = N3.frac (14613439165130354387300431889169133483029442242423239864623458006640569457481326921127252756741922543273502006201) (1214440863509094921498362797768444160044917828916578793477881303161011122497564741387421330398636159449186697144664686287801) := rfl
  have hBridge3 : q11EdgeS004G038082P05LogY = N3.frac (-164617212571) (2034406042981) := rfl
  have hInt4 : (2034406042981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2034406042981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4138807947717610419366361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-164617212571 : Int) * (-164617212571 : Int) * (4138807947717610419366361 : Int) = (27098826674645800430041 : Int) * 2034406042981 * 2034406042981 := rfl
  have hBridge8 : (q11EdgeS004G038082P05LogY * q11EdgeS004G038082P05LogY) = N3.frac (27098826674645800430041) (4138807947717610419366361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P05LogY ^ 2) = (q11EdgeS004G038082P05LogY * q11EdgeS004G038082P05LogY) := pow_two q11EdgeS004G038082P05LogY
  have hBridge10 : (q11EdgeS004G038082P05LogY ^ 2) = N3.frac (27098826674645800430041) (4138807947717610419366361) := hBridge9.trans hBridge8
  have hInt11 : (1214440863509094921498362797768444160044917828916578793477881303161011122497564741387421330398636159449186697144664686287801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4138807947717610419366361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5026337497924479785233172281016458315075332958903104223445539470999392646899300727987768164487172393146192842266076829217385124648655929331704062161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14613439165130354387300431889169133483029442242423239864623458006640569457481326921127252756741922543273502006201 : Int) * (27098826674645800430041 : Int) * (5026337497924479785233172281016458315075332958903104223445539470999392646899300727987768164487172393146192842266076829217385124648655929331704062161 : Int) = (396007055056348103454869045405078076110475232219845012816579612474976656548169675216516062143129334268490731783531312232958682048684241 : Int) * 1214440863509094921498362797768444160044917828916578793477881303161011122497564741387421330398636159449186697144664686287801 * 4138807947717610419366361 := rfl
  have hBridge15 : (q11EdgeS004G038082P05LogP5 * (q11EdgeS004G038082P05LogY ^ 2)) = N3.frac (396007055056348103454869045405078076110475232219845012816579612474976656548169675216516062143129334268490731783531312232958682048684241) (5026337497924479785233172281016458315075332958903104223445539470999392646899300727987768164487172393146192842266076829217385124648655929331704062161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5026337497924479785233172281016458315075332958903104223445539470999392646899300727987768164487172393146192842266076829217385124648655929331704062161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5026337497924479785233172281016458315075332958903104223445539470999392646899300727987768164487172393146192842266076829217385124648655929331704062161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (396007055056348103454869045405078076110475232219845012816579612474976656548169675216516062143129334268490731783531312232958682048684241 : Int) * 5026337497924479785233172281016458315075332958903104223445539470999392646899300727987768164487172393146192842266076829217385124648655929331704062161 = (396007055056348103454869045405078076110475232219845012816579612474976656548169675216516062143129334268490731783531312232958682048684241 : Int) * 5026337497924479785233172281016458315075332958903104223445539470999392646899300727987768164487172393146192842266076829217385124648655929331704062161 := rfl
  have hBridge19 : (q11EdgeS004G038082P05LogP5 * (q11EdgeS004G038082P05LogY ^ 2)) = q11EdgeS004G038082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P05LogY ^ 2) 5 q11EdgeS004G038082P05LogP5 q11EdgeS004G038082P05LogP6 q11EdgeS004G038082P05LogP5_exact hBridge19
def q11EdgeS004G038082P05LogPositive : QI := ⟨((583796026597 : Rat) / 1099511627776), ((583796026599 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G038082P05LogPositive_exact : logPos q11EdgeS004G038082P05LogArgument q11EdgeS004G038082P05LogK = q11EdgeS004G038082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G038082P05LogArgument q11EdgeS004G038082P05LogK q11EdgeS004G038082P05LogDown q11EdgeS004G038082P05LogUp q11EdgeS004G038082P05LogY q11EdgeS004G038082P05LogH0 q11EdgeS004G038082P05LogP6 q11EdgeS004G038082P05LogPositive
    q11EdgeS004G038082P05LogDown_exact q11EdgeS004G038082P05LogUp_exact q11EdgeS004G038082P05LogY_exact q11EdgeS004G038082P05LogH0_exact q11EdgeS004G038082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082P05LogDown = N3.frac (934894415205) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G038082P05LogUp = N3.frac (467447207603) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G038082P05LogY = N3.frac (-164617212571) (2034406042981) := rfl
  have hBridge7 : q11EdgeS004G038082P05LogH0 = N3.frac (602465410991462864940002291501896559862009634661020172180245954196681328916071535559421293762778977470331513815726276891412884) (601148227437001986141689584895379859222234325313706502771551245064700505636294546986773558547324898927347415086609019712461495) := rfl
  have hBridge8 : q11EdgeS004G038082P05LogP6 = N3.frac (396007055056348103454869045405078076110475232219845012816579612474976656548169675216516062143129334268490731783531312232958682048684241) (5026337497924479785233172281016458315075332958903104223445539470999392646899300727987768164487172393146192842266076829217385124648655929331704062161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (934894415205 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 934894415204 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G038082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2034406042981 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2034406042980 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-164617212571 : Int) * 1 < (0 : Int) * 2034406042981 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 164617212570 rfl
  have hBridge16 : q11EdgeS004G038082P05LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G038082P05LogY) = N3.frac (164617212571) (2034406042981) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-164617212571) (2034406042981))
  have hInt18 : (2034406042981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (601148227437001986141689584895379859222234325313706502771551245064700505636294546986773558547324898927347415086609019712461495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1222979586625153426088352508004630206269190574055009927785879677891141160995403876910749972188543378249760626133007157194692216458277516595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-164617212571 : Int) * (602465410991462864940002291501896559862009634661020172180245954196681328916071535559421293762778977470331513815726276891412884 : Int) * (1222979586625153426088352508004630206269190574055009927785879677891141160995403876910749972188543378249760626133007157194692216458277516595 : Int) = (-99176176627856522304081020381394812844458066456243207211514568769057819864923716987427640517091223381923582655643635845784119809956164764 : Int) * 2034406042981 * 601148227437001986141689584895379859222234325313706502771551245064700505636294546986773558547324898927347415086609019712461495 := rfl
  have hBridge22 : (q11EdgeS004G038082P05LogY * q11EdgeS004G038082P05LogH0) = N3.frac (-99176176627856522304081020381394812844458066456243207211514568769057819864923716987427640517091223381923582655643635845784119809956164764) (1222979586625153426088352508004630206269190574055009927785879677891141160995403876910749972188543378249760626133007157194692216458277516595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1222979586625153426088352508004630206269190574055009927785879677891141160995403876910749972188543378249760626133007157194692216458277516595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1222979586625153426088352508004630206269190574055009927785879677891141160995403876910749972188543378249760626133007157194692216458277516595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-99176176627856522304081020381394812844458066456243207211514568769057819864923716987427640517091223381923582655643635845784119809956164764 : Int) * (1222979586625153426088352508004630206269190574055009927785879677891141160995403876910749972188543378249760626133007157194692216458277516595 : Int) = (-198352353255713044608162040762789625688916132912486414423029137538115639729847433974855281034182446763847165311287271691568239619912329528 : Int) * 1 * 1222979586625153426088352508004630206269190574055009927785879677891141160995403876910749972188543378249760626133007157194692216458277516595 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G038082P05LogY * q11EdgeS004G038082P05LogH0)) = N3.frac (-198352353255713044608162040762789625688916132912486414423029137538115639729847433974855281034182446763847165311287271691568239619912329528) (1222979586625153426088352508004630206269190574055009927785879677891141160995403876910749972188543378249760626133007157194692216458277516595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2034406042981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5026337497924479785233172281016458315075332958903104223445539470999392646899300727987768164487172393146192842266076829217385124648655929331704062161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10225611379839561220249142736640546705307542663843114557417268800950722400232714153201528070083953917474130225279674851259071798488403557091875232890683661741941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (164617212571 : Int) * (396007055056348103454869045405078076110475232219845012816579612474976656548169675216516062143129334268490731783531312232958682048684241 : Int) * (10225611379839561220249142736640546705307542663843114557417268800950722400232714153201528070083953917474130225279674851259071798488403557091875232890683661741941 : Int) = (65189577561826556129402877152415588457929818182164814679501105499938035689252906526093255051851367446421853581352919982887532035068255471554793611 : Int) * 2034406042981 * 5026337497924479785233172281016458315075332958903104223445539470999392646899300727987768164487172393146192842266076829217385124648655929331704062161 := rfl
  have hBridge32 : ((-q11EdgeS004G038082P05LogY) * q11EdgeS004G038082P05LogP6) = N3.frac (65189577561826556129402877152415588457929818182164814679501105499938035689252906526093255051851367446421853581352919982887532035068255471554793611) (10225611379839561220249142736640546705307542663843114557417268800950722400232714153201528070083953917474130225279674851259071798488403557091875232890683661741941) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2034406042981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2034406042981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4138807947717610419366361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-164617212571 : Int) * (-164617212571 : Int) * (4138807947717610419366361 : Int) = (27098826674645800430041 : Int) * 2034406042981 * 2034406042981 := rfl
  have hBridge37 : (q11EdgeS004G038082P05LogY * q11EdgeS004G038082P05LogY) = N3.frac (27098826674645800430041) (4138807947717610419366361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G038082P05LogY ^ 2) = (q11EdgeS004G038082P05LogY * q11EdgeS004G038082P05LogY) := pow_two q11EdgeS004G038082P05LogY
  have hBridge39 : (q11EdgeS004G038082P05LogY ^ 2) = N3.frac (27098826674645800430041) (4138807947717610419366361) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4138807947717610419366361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4138807947717610419366361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4138807947717610419366361 - (27098826674645800430041 : Int) * 1) * (4138807947717610419366361 : Int) = (4111709121042964618936320 : Int) * 1 * 4138807947717610419366361 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G038082P05LogY ^ 2)) = N3.frac (4111709121042964618936320) (4138807947717610419366361) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (10225611379839561220249142736640546705307542663843114557417268800950722400232714153201528070083953917474130225279674851259071798488403557091875232890683661741941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4138807947717610419366361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (10158659234698985458541669154985867646504948210035803249980193004901539310105782515842362187451588062083552700444977570124763835071109383969955122318600484945920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4111709121042964618936320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (65189577561826556129402877152415588457929818182164814679501105499938035689252906526093255051851367446421853581352919982887532035068255471554793611 : Int) * 4138807947717610419366361 * (10158659234698985458541669154985867646504948210035803249980193004901539310105782515842362187451588062083552700444977570124763835071109383969955122318600484945920 : Int) = (65189577561826556129402877152415588457929818182164814679501105499938035689252906526093255051851367446421853581352919982887532035068255471554793611 : Int) * 10225611379839561220249142736640546705307542663843114557417268800950722400232714153201528070083953917474130225279674851259071798488403557091875232890683661741941 * (4111709121042964618936320 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G038082P05LogY) * q11EdgeS004G038082P05LogP6) / ((1 : Rat) - (q11EdgeS004G038082P05LogY ^ 2))) = N3.frac (65189577561826556129402877152415588457929818182164814679501105499938035689252906526093255051851367446421853581352919982887532035068255471554793611) (10158659234698985458541669154985867646504948210035803249980193004901539310105782515842362187451588062083552700444977570124763835071109383969955122318600484945920) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (10158659234698985458541669154985867646504948210035803249980193004901539310105782515842362187451588062083552700444977570124763835071109383969955122318600484945920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (5079329617349492729270834577492933823252474105017901624990096502450769655052891257921181093725794031041776350222488785062381917535554691984977561159300242472960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (65189577561826556129402877152415588457929818182164814679501105499938035689252906526093255051851367446421853581352919982887532035068255471554793611 : Int) * (5079329617349492729270834577492933823252474105017901624990096502450769655052891257921181093725794031041776350222488785062381917535554691984977561159300242472960 : Int) = (65189577561826556129402877152415588457929818182164814679501105499938035689252906526093255051851367446421853581352919982887532035068255471554793611 : Int) * 1 * 10158659234698985458541669154985867646504948210035803249980193004901539310105782515842362187451588062083552700444977570124763835071109383969955122318600484945920 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G038082P05LogY) * q11EdgeS004G038082P05LogP6) / ((1 : Rat) - (q11EdgeS004G038082P05LogY ^ 2)))) = N3.frac (65189577561826556129402877152415588457929818182164814679501105499938035689252906526093255051851367446421853581352919982887532035068255471554793611) (5079329617349492729270834577492933823252474105017901624990096502450769655052891257921181093725794031041776350222488785062381917535554691984977561159300242472960) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G038082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G038082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G038082P05LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G038082P05LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((467447207603 : Int) * 1099511627776 - (934894415205 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G038082P05LogUp - q11EdgeS004G038082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (934894415205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (934894415205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (934894415205 : Int) = (1 : Int) * 1099511627776 * (934894415205 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G038082P05LogUp - q11EdgeS004G038082P05LogDown) / q11EdgeS004G038082P05LogDown) = N3.frac (1) (934894415205) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1222979586625153426088352508004630206269190574055009927785879677891141160995403876910749972188543378249760626133007157194692216458277516595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (5079329617349492729270834577492933823252474105017901624990096502450769655052891257921181093725794031041776350222488785062381917535554691984977561159300242472960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (3724841719389628001465278690161484803718481010346461191659404101797231080372120255808866135398915622763969323496491775712413406192740107455650211516820177813504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-198352353255713044608162040762789625688916132912486414423029137538115639729847433974855281034182446763847165311287271691568239619912329528 : Int) * 5079329617349492729270834577492933823252474105017901624990096502450769655052891257921181093725794031041776350222488785062381917535554691984977561159300242472960 - (65189577561826556129402877152415588457929818182164814679501105499938035689252906526093255051851367446421853581352919982887532035068255471554793611 : Int) * 1222979586625153426088352508004630206269190574055009927785879677891141160995403876910749972188543378249760626133007157194692216458277516595) * (3724841719389628001465278690161484803718481010346461191659404101797231080372120255808866135398915622763969323496491775712413406192740107455650211516820177813504 : Int) = (-604123837082900771724888877792962881399008318979255175038091377944637543684573222095331154112287214513897367421945463053614411533811184195408233343328734765431 : Int) * 1222979586625153426088352508004630206269190574055009927785879677891141160995403876910749972188543378249760626133007157194692216458277516595 * 5079329617349492729270834577492933823252474105017901624990096502450769655052891257921181093725794031041776350222488785062381917535554691984977561159300242472960 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G038082P05LogY * q11EdgeS004G038082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS004G038082P05LogY) * q11EdgeS004G038082P05LogP6) / ((1 : Rat) - (q11EdgeS004G038082P05LogY ^ 2))))) = N3.frac (-604123837082900771724888877792962881399008318979255175038091377944637543684573222095331154112287214513897367421945463053614411533811184195408233343328734765431) (3724841719389628001465278690161484803718481010346461191659404101797231080372120255808866135398915622763969323496491775712413406192740107455650211516820177813504) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G038082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3724841719389628001465278690161484803718481010346461191659404101797231080372120255808866135398915622763969323496491775712413406192740107455650211516820177813504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1776142940230192185146941514092199708804359917805891605214788485430350818811473968414719646167238055593475972889181030136305525871629766204667192228708352000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-604123837082900771724888877792962881399008318979255175038091377944637543684573222095331154112287214513897367421945463053614411533811184195408233343328734765431 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 3724841719389628001465278690161484803718481010346461191659404101797231080372120255808866135398915622763969323496491775712413406192740107455650211516820177813504) * (1776142940230192185146941514092199708804359917805891605214788485430350818811473968414719646167238055593475972889181030136305525871629766204667192228708352000000000000000000000 : Int) = (943059777614631103435888506826194219806632704420201103420139353767039146872713473764552640331362754946122455540180970563400596441347240495102619764460840390112512056565978909 : Int) * 3724841719389628001465278690161484803718481010346461191659404101797231080372120255808866135398915622763969323496491775712413406192740107455650211516820177813504 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G038082P05LogY * q11EdgeS004G038082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS004G038082P05LogY) * q11EdgeS004G038082P05LogP6) / ((1 : Rat) - (q11EdgeS004G038082P05LogY ^ 2))))) + ((q11EdgeS004G038082P05LogK : Rat) * L2.lo)) = N3.frac (943059777614631103435888506826194219806632704420201103420139353767039146872713473764552640331362754946122455540180970563400596441347240495102619764460840390112512056565978909) (1776142940230192185146941514092199708804359917805891605214788485430350818811473968414719646167238055593475972889181030136305525871629766204667192228708352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1222979586625153426088352508004630206269190574055009927785879677891141160995403876910749972188543378249760626133007157194692216458277516595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5079329617349492729270834577492933823252474105017901624990096502450769655052891257921181093725794031041776350222488785062381917535554691984977561159300242472960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (55872625790844420021979180352422272055777215155196917874891061526958466205581803837132992030983734341459539852447376635686201092891101611834753172752302667202560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-198352353255713044608162040762789625688916132912486414423029137538115639729847433974855281034182446763847165311287271691568239619912329528 : Int) * 5079329617349492729270834577492933823252474105017901624990096502450769655052891257921181093725794031041776350222488785062381917535554691984977561159300242472960 + (65189577561826556129402877152415588457929818182164814679501105499938035689252906526093255051851367446421853581352919982887532035068255471554793611 : Int) * 1222979586625153426088352508004630206269190574055009927785879677891141160995403876910749972188543378249760626133007157194692216458277516595) * (55872625790844420021979180352422272055777215155196917874891061526958466205581803837132992030983734341459539852447376635686201092891101611834753172752302667202560 : Int) = (-9061857556242077405166972982659596357687771641742753169571363043246614130947599694644803747740734166097319781245360665025426408767544237226351998529556816022023 : Int) * 1222979586625153426088352508004630206269190574055009927785879677891141160995403876910749972188543378249760626133007157194692216458277516595 * 5079329617349492729270834577492933823252474105017901624990096502450769655052891257921181093725794031041776350222488785062381917535554691984977561159300242472960 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G038082P05LogY * q11EdgeS004G038082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G038082P05LogY) * q11EdgeS004G038082P05LogP6) / ((1 : Rat) - (q11EdgeS004G038082P05LogY ^ 2))))) = N3.frac (-9061857556242077405166972982659596357687771641742753169571363043246614130947599694644803747740734166097319781245360665025426408767544237226351998529556816022023) (55872625790844420021979180352422272055777215155196917874891061526958466205581803837132992030983734341459539852447376635686201092891101611834753172752302667202560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (55872625790844420021979180352422272055777215155196917874891061526958466205581803837132992030983734341459539852447376635686201092891101611834753172752302667202560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (934894415205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (55872625790844420021979180352422272055777215155196917874891061526958466205581803837132992030983734341459539852447376635686201092891101611834753172752302667202560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-9061857556242077405166972982659596357687771641742753169571363043246614130947599694644803747740734166097319781245360665025426408767544237226351998529556816022023 : Int) * 934894415205 + (1 : Int) * 55872625790844420021979180352422272055777215155196917874891061526958466205581803837132992030983734341459539852447376635686201092891101611834753172752302667202560) * (55872625790844420021979180352422272055777215155196917874891061526958466205581803837132992030983734341459539852447376635686201092891101611834753172752302667202560 : Int) = (-9061857556182313837343548891910078679000204396060976442099488383750272229781992264562303703422659506355365467512125981473343934825811155063447196313534091446791 : Int) * 55872625790844420021979180352422272055777215155196917874891061526958466205581803837132992030983734341459539852447376635686201092891101611834753172752302667202560 * 934894415205 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G038082P05LogY * q11EdgeS004G038082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G038082P05LogY) * q11EdgeS004G038082P05LogP6) / ((1 : Rat) - (q11EdgeS004G038082P05LogY ^ 2))))) + ((q11EdgeS004G038082P05LogUp - q11EdgeS004G038082P05LogDown) / q11EdgeS004G038082P05LogDown)) = N3.frac (-9061857556182313837343548891910078679000204396060976442099488383750272229781992264562303703422659506355365467512125981473343934825811155063447196313534091446791) (55872625790844420021979180352422272055777215155196917874891061526958466205581803837132992030983734341459539852447376635686201092891101611834753172752302667202560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G038082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (55872625790844420021979180352422272055777215155196917874891061526958466205581803837132992030983734341459539852447376635686201092891101611834753172752302667202560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (5328428820690576555440824542276599126413079753417674815644365456291052456434421905244158938501714166780427918667543090408916577614889298614001576686125056000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-9061857556182313837343548891910078679000204396060976442099488383750272229781992264562303703422659506355365467512125981473343934825811155063447196313534091446791 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 55872625790844420021979180352422272055777215155196917874891061526958466205581803837132992030983734341459539852447376635686201092891101611834753172752302667202560) * (5328428820690576555440824542276599126413079753417674815644365456291052456434421905244158938501714166780427918667543090408916577614889298614001576686125056000000000000000000000 : Int) = (2829179332849729581458793993834372698673790970714929315769571379761056237935788081395989280329723499212435439497286199603746613736750383947863029822680162127836921352341093033 : Int) * 55872625790844420021979180352422272055777215155196917874891061526958466205581803837132992030983734341459539852447376635686201092891101611834753172752302667202560 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G038082P05LogY * q11EdgeS004G038082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G038082P05LogY) * q11EdgeS004G038082P05LogP6) / ((1 : Rat) - (q11EdgeS004G038082P05LogY ^ 2))))) + ((q11EdgeS004G038082P05LogUp - q11EdgeS004G038082P05LogDown) / q11EdgeS004G038082P05LogDown)) + ((q11EdgeS004G038082P05LogK : Rat) * L2.hi)) = N3.frac (2829179332849729581458793993834372698673790970714929315769571379761056237935788081395989280329723499212435439497286199603746613736750383947863029822680162127836921352341093033) (5328428820690576555440824542276599126413079753417674815644365456291052456434421905244158938501714166780427918667543090408916577614889298614001576686125056000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1776142940230192185146941514092199708804359917805891605214788485430350818811473968414719646167238055593475972889181030136305525871629766204667192228708352000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (583796026597 : Int) * 1776142940230192185146941514092199708804359917805891605214788485430350818811473968414719646167238055593475972889181030136305525871629766204667192228708352000000000000000000000 ≤ (943059777614631103435888506826194219806632704420201103420139353767039146872713473764552640331362754946122455540180970563400596441347240495102619764460840390112512056565978909 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 436552750087382083145622623327307153443356077477059143127496264027546623497935659027993701871432581917788714781650286122934708259245713499995561193496843099284858977474576384 rfl
  have hInt115 : (943059777614631103435888506826194219806632704420201103420139353767039146872713473764552640331362754946122455540180970563400596441347240495102619764460840390112512056565978909 : Int) * 1099511627776 < ((583796026597 : Int)+1) * 1776142940230192185146941514092199708804359917805891605214788485430350818811473968414719646167238055593475972889181030136305525871629766204667192228708352000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1339590190142810102001318890764892555361003840328832462087292221402804195313538309386725944295805473675687258107530744013370817612384052704671631035211508900715141022525423615 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G038082P05LogY * q11EdgeS004G038082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS004G038082P05LogY) * q11EdgeS004G038082P05LogP6) / ((1 : Rat) - (q11EdgeS004G038082P05LogY ^ 2))))) + ((q11EdgeS004G038082P05LogK : Rat) * L2.lo))) = N3.frac (583796026597) 1099511627776 := root129_rdn_cert (583796026597 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (5328428820690576555440824542276599126413079753417674815644365456291052456434421905244158938501714166780427918667543090408916577614889298614001576686125056000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((583796026599 : Int)-1) * 5328428820690576555440824542276599126413079753417674815644365456291052456434421905244158938501714166780427918667543090408916577614889298614001576686125056000000000000000000000 < (2829179332849729581458793993834372698673790970714929315769571379761056237935788081395989280329723499212435439497286199603746613736750383947863029822680162127836921352341093033 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2398277423090946732722594582239994578222910369350611461177539819854108704411308707494892636723438870712345733181304416317292232622632038759297814071321709985046429088882884607 rfl
  have hInt119 : (2829179332849729581458793993834372698673790970714929315769571379761056237935788081395989280329723499212435439497286199603746613736750383947863029822680162127836921352341093033 : Int) * 1099511627776 ≤ (583796026599 : Int) * 5328428820690576555440824542276599126413079753417674815644365456291052456434421905244158938501714166780427918667543090408916577614889298614001576686125056000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2930151397599629822718229960036604548190169384067063354466825636436943752023113197749266301778275296068082185486238674091624344992257259854703762614803346014953570911117115392 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G038082P05LogY * q11EdgeS004G038082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G038082P05LogY) * q11EdgeS004G038082P05LogP6) / ((1 : Rat) - (q11EdgeS004G038082P05LogY ^ 2))))) + ((q11EdgeS004G038082P05LogUp - q11EdgeS004G038082P05LogDown) / q11EdgeS004G038082P05LogDown)) + ((q11EdgeS004G038082P05LogK : Rat) * L2.hi))) = N3.frac (583796026599) 1099511627776 := root129_rup_cert (583796026599 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G038082P05LogPositive.lo = N3.frac (583796026597) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G038082P05LogPositive.hi = N3.frac (583796026599) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (583796026597 : Int) * 1099511627776 = (583796026597 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G038082P05LogY * q11EdgeS004G038082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS004G038082P05LogY) * q11EdgeS004G038082P05LogP6) / ((1 : Rat) - (q11EdgeS004G038082P05LogY ^ 2))))) + ((q11EdgeS004G038082P05LogK : Rat) * L2.lo))) = q11EdgeS004G038082P05LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (583796026599 : Int) * 1099511627776 = (583796026599 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G038082P05LogY * q11EdgeS004G038082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G038082P05LogY) * q11EdgeS004G038082P05LogP6) / ((1 : Rat) - (q11EdgeS004G038082P05LogY ^ 2))))) + ((q11EdgeS004G038082P05LogUp - q11EdgeS004G038082P05LogDown) / q11EdgeS004G038082P05LogDown)) + ((q11EdgeS004G038082P05LogK : Rat) * L2.hi))) = q11EdgeS004G038082P05LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G038082P05LogValue : QI := ⟨((583796026597 : Rat) / 1099511627776), ((583796026599 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G038082P05LogValue_exact : logI q11EdgeS004G038082P05LogArgument = q11EdgeS004G038082P05LogValue := by
  refine q11LogI082_exact q11EdgeS004G038082P05LogArgument q11EdgeS004G038082P05LogK q11EdgeS004G038082P05LogPositive q11EdgeS004G038082P05LogValue q11EdgeS004G038082P05LogK_exact q11EdgeS004G038082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082P05LogArgument = N3.frac (33904923010568764635267662165181580554809) (19937469131617878332108415876583506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (19937469131617878332108415876583506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19937469131617878332108415876583506249999 rfl
  have hInt7 : (0 : Int) * 19937469131617878332108415876583506250000 < (33904923010568764635267662165181580554809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33904923010568764635267662165181580554808 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G038082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G038082P05LogPositive.lo = N3.frac (583796026597) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G038082P05LogPositive.hi = N3.frac (583796026599) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G038082P05LogValue.lo = N3.frac (583796026597) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G038082P05LogValue.hi = N3.frac (583796026599) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (583796026597 : Int) * 1099511627776 = (583796026597 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G038082P05LogPositive.lo = q11EdgeS004G038082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (583796026599 : Int) * 1099511627776 = (583796026599 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G038082P05LogPositive.hi = q11EdgeS004G038082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G038082P05AtanMagnitude : Rat := ((110901654243187892053 : Rat) / 146988931885000000000)
def q11EdgeS004G038082P05AtanReduced : Rat := ((110901654243187892053 : Rat) / 146988931885000000000)
def q11EdgeS004G038082P05AtanRatio : Rat := ((2639821317751568212 : Rat) / 920660690269563676159)
def q11EdgeS004G038082P05AtanDown : Rat := ((788160683 : Rat) / 274877906944)
def q11EdgeS004G038082P05AtanUp : Rat := ((3152642733 : Rat) / 1099511627776)
def q11EdgeS004G038082P05AtanIndex : Nat := 3
theorem q11EdgeS004G038082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G038082P05AtanArgument = q11EdgeS004G038082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS004G038082P05AtanArgument = N3.frac (110901654243187892053) (146988931885000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (146988931885000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 146988931884999999999 rfl
  have hInt5 : (0 : Int) * 146988931885000000000 ≤ (110901654243187892053 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 110901654243187892053 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G038082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G038082P05AtanMagnitude = N3.frac (110901654243187892053) (146988931885000000000) := rfl
  have hInt8 : (146988931885000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (146988931885000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (110901654243187892053 : Int) * 146988931885000000000 = (110901654243187892053 : Int) * 146988931885000000000 := rfl
  have hBridge11 : q11EdgeS004G038082P05AtanArgument = q11EdgeS004G038082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G038082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS004G038082P05AtanMagnitude = q11EdgeS004G038082P05AtanReduced := by
  have hBridge1 : q11EdgeS004G038082P05AtanMagnitude = N3.frac (110901654243187892053) (146988931885000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (146988931885000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 146988931884999999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (110901654243187892053 : Int) * 1 ≤ (1 : Int) * 146988931885000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36087277641812107947 rfl
  have hBridge6 : q11EdgeS004G038082P05AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G038082P05AtanReduced = N3.frac (110901654243187892053) (146988931885000000000) := rfl
  have hInt8 : (146988931885000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (146988931885000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (110901654243187892053 : Int) * 146988931885000000000 = (110901654243187892053 : Int) * 146988931885000000000 := rfl
  have hBridge11 : q11EdgeS004G038082P05AtanMagnitude = q11EdgeS004G038082P05AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G038082P05AtanIndex_exact : atIdx q11EdgeS004G038082P05AtanReduced = q11EdgeS004G038082P05AtanIndex := by
  have hBridge1 : q11EdgeS004G038082P05AtanReduced = N3.frac (110901654243187892053) (146988931885000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (146988931885000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 146988931884999999999 rfl
  have hInt12 : (1 : Int) * 146988931885000000000 ≤ (110901654243187892053 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 740224302060503136424 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G038082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (146988931885000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 146988931884999999999 rfl
  have hInt24 : (3 : Int) * 146988931885000000000 ≤ (110901654243187892053 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 446246438290503136424 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G038082P05AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (146988931885000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 146988931884999999999 rfl
  have hInt36 : (5 : Int) * 146988931885000000000 ≤ (110901654243187892053 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 152268574520503136424 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G038082P05AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G038082P05AtanIndex]
theorem q11EdgeS004G038082P05AtanRatio_exact : (q11EdgeS004G038082P05AtanReduced - (q11EdgeS004G038082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS004G038082P05AtanReduced * ((q11EdgeS004G038082P05AtanIndex : Rat) / 4)) = q11EdgeS004G038082P05AtanRatio := by
  have hBridge1 : q11EdgeS004G038082P05AtanReduced = N3.frac (110901654243187892053) (146988931885000000000) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G038082P05AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G038082P05AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G038082P05AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G038082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (146988931885000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (146988931885000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((110901654243187892053 : Int) * 4 - (3 : Int) * 146988931885000000000) * (146988931885000000000 : Int) = (659955329437892053 : Int) * 146988931885000000000 * 4 := rfl
  have hBridge16 : (q11EdgeS004G038082P05AtanReduced - ((q11EdgeS004G038082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (659955329437892053) (146988931885000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (146988931885000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (587955727540000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (110901654243187892053 : Int) * (3 : Int) * (587955727540000000000 : Int) = (332704962729563676159 : Int) * 146988931885000000000 * 4 := rfl
  have hBridge22 : (q11EdgeS004G038082P05AtanReduced * ((q11EdgeS004G038082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (332704962729563676159) (587955727540000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (587955727540000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (587955727540000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 587955727540000000000 + (332704962729563676159 : Int) * 1) * (587955727540000000000 : Int) = (920660690269563676159 : Int) * 1 * 587955727540000000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G038082P05AtanReduced * ((q11EdgeS004G038082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (920660690269563676159) (587955727540000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (146988931885000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (587955727540000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (920660690269563676159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (920660690269563676159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (659955329437892053 : Int) * 587955727540000000000 * (920660690269563676159 : Int) = (2639821317751568212 : Int) * 146988931885000000000 * (920660690269563676159 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G038082P05AtanReduced - ((q11EdgeS004G038082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G038082P05AtanReduced * ((q11EdgeS004G038082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2639821317751568212) (920660690269563676159) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G038082P05AtanRatio = N3.frac (2639821317751568212) (920660690269563676159) := rfl
  have hInt35 : (920660690269563676159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (920660690269563676159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2639821317751568212 : Int) * 920660690269563676159 = (2639821317751568212 : Int) * 920660690269563676159 := rfl
  have hBridge38 : ((q11EdgeS004G038082P05AtanReduced - ((q11EdgeS004G038082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G038082P05AtanReduced * ((q11EdgeS004G038082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G038082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G038082P05AtanDown_exact : rdn q11EdgeS004G038082P05AtanRatio = q11EdgeS004G038082P05AtanDown := by
  have hBridge1 : q11EdgeS004G038082P05AtanRatio = N3.frac (2639821317751568212) (920660690269563676159) := rfl
  have hInt2 : 0 < (920660690269563676159 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (3152642732 : Int) * 920660690269563676159 ≤ (2639821317751568212 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 302369044698944830124 rfl
  have hInt4 : (2639821317751568212 : Int) * 1099511627776 < ((3152642732 : Int)+1) * 920660690269563676159 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 618291645570618846034 rfl
  have hBridge5 : (rdn q11EdgeS004G038082P05AtanRatio) = N3.frac (3152642732) 1099511627776 := root129_rdn_cert (3152642732 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G038082P05AtanDown = N3.frac (788160683) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3152642732 : Int) * 274877906944 = (788160683 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G038082P05AtanRatio) = q11EdgeS004G038082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G038082P05AtanUp_exact : rup q11EdgeS004G038082P05AtanRatio = q11EdgeS004G038082P05AtanUp := by
  have hBridge1 : q11EdgeS004G038082P05AtanRatio = N3.frac (2639821317751568212) (920660690269563676159) := rfl
  have hInt2 : 0 < (920660690269563676159 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((3152642733 : Int)-1) * 920660690269563676159 < (2639821317751568212 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 302369044698944830123 rfl
  have hInt4 : (2639821317751568212 : Int) * 1099511627776 ≤ (3152642733 : Int) * 920660690269563676159 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 618291645570618846035 rfl
  have hBridge5 : (rup q11EdgeS004G038082P05AtanRatio) = N3.frac (3152642733) 1099511627776 := root129_rup_cert (3152642733 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G038082P05AtanUp = N3.frac (3152642733) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3152642733 : Int) * 1099511627776 = (3152642733 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G038082P05AtanRatio) = q11EdgeS004G038082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G038082P05AtanH0 : Rat := ((8532973582408381997057459435767604952333833861033261488417341293587500436942166205448715699282611826540332767519545533 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS004G038082P05AtanH1 : Rat := ((37644239148080971862559087739101703417880678248908411974308451814443753424027069936599216649563 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS004G038082P05AtanH2 : Rat := ((298930133183920284560969121182701903856977555905055284604206298962095053 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS004G038082P05AtanH3 : Rat := ((565186472237838291254361700871394567311195691919 : Rat) / (693 * 2 ^ 152))
def q11EdgeS004G038082P05AtanH4 : Rat := ((831130910209697514372095 : Rat) / (99 * 2 ^ 76))
def q11EdgeS004G038082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G038082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G038082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G038082P05AtanP1 : Rat := ((621197262227026489 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G038082P05AtanP2 : Rat := ((385886038598353110788087262707667121 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G038082P05AtanP3 : Rat := ((239711350708929622627845057735524996250765001861368169 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G038082P05AtanP4 : Rat := ((148908034785129666852006547998834664897234015032256152093418158144428641 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G038082P05AtanP5 : Rat := ((92501263532129375684596484498098402222034691574414947607233264018820796795957331277271449 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G038082P05AtanP6 : Rat := ((57461531658699454292803782600480082924248873908019369169824062788203714372509982275036629263261460566412561 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G038082P05AtanH6_exact : hsum (-q11EdgeS004G038082P05AtanDown ^ 2) 6 0 = q11EdgeS004G038082P05AtanH6 := by
  have hBridge1 : q11EdgeS004G038082P05AtanDown = N3.frac (788160683) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (788160683 : Int) * (788160683 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (621197262227026489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G038082P05AtanDown * q11EdgeS004G038082P05AtanDown) = N3.frac (621197262227026489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P05AtanDown ^ 2) = (q11EdgeS004G038082P05AtanDown * q11EdgeS004G038082P05AtanDown) := pow_two q11EdgeS004G038082P05AtanDown
  have hBridge8 : (q11EdgeS004G038082P05AtanDown ^ 2) = N3.frac (621197262227026489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082P05AtanDown ^ 2)) = N3.frac (-621197262227026489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (621197262227026489) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G038082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G038082P05AtanH5_exact : hsum (-q11EdgeS004G038082P05AtanDown ^ 2) 5 1 = q11EdgeS004G038082P05AtanH5 := by
  have hBridge1 : q11EdgeS004G038082P05AtanDown = N3.frac (788160683) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (788160683 : Int) * (788160683 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (621197262227026489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G038082P05AtanDown * q11EdgeS004G038082P05AtanDown) = N3.frac (621197262227026489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P05AtanDown ^ 2) = (q11EdgeS004G038082P05AtanDown * q11EdgeS004G038082P05AtanDown) := pow_two q11EdgeS004G038082P05AtanDown
  have hBridge8 : (q11EdgeS004G038082P05AtanDown ^ 2) = N3.frac (621197262227026489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082P05AtanDown ^ 2)) = N3.frac (-621197262227026489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (621197262227026489) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-621197262227026489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G038082P05AtanDown ^ 2)) * q11EdgeS004G038082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G038082P05AtanDown ^ 2)) * q11EdgeS004G038082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G038082P05AtanDown ^ 2)) * q11EdgeS004G038082P05AtanH6)) = q11EdgeS004G038082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082P05AtanDown ^ 2) 5 0 q11EdgeS004G038082P05AtanH6 q11EdgeS004G038082P05AtanH5 q11EdgeS004G038082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b0d7d85d2d19be92 : q11EdgeS004G038082P05AtanH4 = N3.frac (831130910209697514372095) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G038082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P05AtanH4_exact : hsum (-q11EdgeS004G038082P05AtanDown ^ 2) 4 2 = q11EdgeS004G038082P05AtanH4 := by
  have hBridge1 : q11EdgeS004G038082P05AtanDown = N3.frac (788160683) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (788160683 : Int) * (788160683 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (621197262227026489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G038082P05AtanDown * q11EdgeS004G038082P05AtanDown) = N3.frac (621197262227026489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P05AtanDown ^ 2) = (q11EdgeS004G038082P05AtanDown * q11EdgeS004G038082P05AtanDown) := pow_two q11EdgeS004G038082P05AtanDown
  have hBridge8 : (q11EdgeS004G038082P05AtanDown ^ 2) = N3.frac (621197262227026489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082P05AtanDown ^ 2)) = N3.frac (-621197262227026489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (621197262227026489) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082P05AtanH4 = N3.frac (831130910209697514372095) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b0d7d85d2d19be92
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-621197262227026489 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-621197262227026489 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G038082P05AtanDown ^ 2)) * q11EdgeS004G038082P05AtanH5) = N3.frac (-621197262227026489) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-621197262227026489 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (831130910209697514372095 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G038082P05AtanDown ^ 2)) * q11EdgeS004G038082P05AtanH5)) = N3.frac (831130910209697514372095) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (831130910209697514372095 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (831130910209697514372095 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G038082P05AtanDown ^ 2)) * q11EdgeS004G038082P05AtanH5)) = q11EdgeS004G038082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082P05AtanDown ^ 2) 4 1 q11EdgeS004G038082P05AtanH5 q11EdgeS004G038082P05AtanH4 q11EdgeS004G038082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_989b39772a4c1c43 : q11EdgeS004G038082P05AtanH3 = N3.frac (565186472237838291254361700871394567311195691919) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G038082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P05AtanH3_exact : hsum (-q11EdgeS004G038082P05AtanDown ^ 2) 3 3 = q11EdgeS004G038082P05AtanH3 := by
  have hBridge1 : q11EdgeS004G038082P05AtanDown = N3.frac (788160683) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (788160683 : Int) * (788160683 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (621197262227026489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G038082P05AtanDown * q11EdgeS004G038082P05AtanDown) = N3.frac (621197262227026489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P05AtanDown ^ 2) = (q11EdgeS004G038082P05AtanDown * q11EdgeS004G038082P05AtanDown) := pow_two q11EdgeS004G038082P05AtanDown
  have hBridge8 : (q11EdgeS004G038082P05AtanDown ^ 2) = N3.frac (621197262227026489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082P05AtanDown ^ 2)) = N3.frac (-621197262227026489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (621197262227026489) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082P05AtanH3 = N3.frac (565186472237838291254361700871394567311195691919) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_989b39772a4c1c43
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082P05AtanH4 = N3.frac (831130910209697514372095) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b0d7d85d2d19be92
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-621197262227026489 : Int) * (831130910209697514372095 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-516296245974520674220432943643813767424455 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G038082P05AtanDown ^ 2)) * q11EdgeS004G038082P05AtanH4) = N3.frac (-516296245974520674220432943643813767424455) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-516296245974520674220432943643813767424455 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (565186472237838291254361700871394567311195691919 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G038082P05AtanDown ^ 2)) * q11EdgeS004G038082P05AtanH4)) = N3.frac (565186472237838291254361700871394567311195691919) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (565186472237838291254361700871394567311195691919 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (565186472237838291254361700871394567311195691919 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G038082P05AtanDown ^ 2)) * q11EdgeS004G038082P05AtanH4)) = q11EdgeS004G038082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082P05AtanDown ^ 2) 3 2 q11EdgeS004G038082P05AtanH4 q11EdgeS004G038082P05AtanH3 q11EdgeS004G038082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_88b7fd43fe7f53c5 : q11EdgeS004G038082P05AtanH2 = N3.frac (298930133183920284560969121182701903856977555905055284604206298962095053) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G038082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P05AtanH2_exact : hsum (-q11EdgeS004G038082P05AtanDown ^ 2) 2 4 = q11EdgeS004G038082P05AtanH2 := by
  have hBridge1 : q11EdgeS004G038082P05AtanDown = N3.frac (788160683) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (788160683 : Int) * (788160683 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (621197262227026489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G038082P05AtanDown * q11EdgeS004G038082P05AtanDown) = N3.frac (621197262227026489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P05AtanDown ^ 2) = (q11EdgeS004G038082P05AtanDown * q11EdgeS004G038082P05AtanDown) := pow_two q11EdgeS004G038082P05AtanDown
  have hBridge8 : (q11EdgeS004G038082P05AtanDown ^ 2) = N3.frac (621197262227026489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082P05AtanDown ^ 2)) = N3.frac (-621197262227026489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (621197262227026489) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082P05AtanH2 = N3.frac (298930133183920284560969121182701903856977555905055284604206298962095053) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_88b7fd43fe7f53c5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082P05AtanH3 = N3.frac (565186472237838291254361700871394567311195691919) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_989b39772a4c1c43
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-621197262227026489 : Int) * (565186472237838291254361700871394567311195691919 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-351092289201896459748420434352210462220290414916613254106296242391 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G038082P05AtanDown ^ 2)) * q11EdgeS004G038082P05AtanH3) = N3.frac (-351092289201896459748420434352210462220290414916613254106296242391) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-351092289201896459748420434352210462220290414916613254106296242391 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298930133183920284560969121182701903856977555905055284604206298962095053 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G038082P05AtanDown ^ 2)) * q11EdgeS004G038082P05AtanH3)) = N3.frac (298930133183920284560969121182701903856977555905055284604206298962095053) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298930133183920284560969121182701903856977555905055284604206298962095053 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298930133183920284560969121182701903856977555905055284604206298962095053 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G038082P05AtanDown ^ 2)) * q11EdgeS004G038082P05AtanH3)) = q11EdgeS004G038082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082P05AtanDown ^ 2) 2 3 q11EdgeS004G038082P05AtanH3 q11EdgeS004G038082P05AtanH2 q11EdgeS004G038082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_615aa19e2156d575 : q11EdgeS004G038082P05AtanH1 = N3.frac (37644239148080971862559087739101703417880678248908411974308451814443753424027069936599216649563) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G038082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P05AtanH1_exact : hsum (-q11EdgeS004G038082P05AtanDown ^ 2) 1 5 = q11EdgeS004G038082P05AtanH1 := by
  have hBridge1 : q11EdgeS004G038082P05AtanDown = N3.frac (788160683) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (788160683 : Int) * (788160683 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (621197262227026489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G038082P05AtanDown * q11EdgeS004G038082P05AtanDown) = N3.frac (621197262227026489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P05AtanDown ^ 2) = (q11EdgeS004G038082P05AtanDown * q11EdgeS004G038082P05AtanDown) := pow_two q11EdgeS004G038082P05AtanDown
  have hBridge8 : (q11EdgeS004G038082P05AtanDown ^ 2) = N3.frac (621197262227026489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082P05AtanDown ^ 2)) = N3.frac (-621197262227026489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (621197262227026489) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082P05AtanH1 = N3.frac (37644239148080971862559087739101703417880678248908411974308451814443753424027069936599216649563) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_615aa19e2156d575
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082P05AtanH2 = N3.frac (298930133183920284560969121182701903856977555905055284604206298962095053) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_88b7fd43fe7f53c5
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-621197262227026489 : Int) * (298930133183920284560969121182701903856977555905055284604206298962095053 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-185694580331011681788582703604998350457666038089937447423689625212995599392393669966858917 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G038082P05AtanDown ^ 2)) * q11EdgeS004G038082P05AtanH2) = N3.frac (-185694580331011681788582703604998350457666038089937447423689625212995599392393669966858917) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-185694580331011681788582703604998350457666038089937447423689625212995599392393669966858917 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37644239148080971862559087739101703417880678248908411974308451814443753424027069936599216649563 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G038082P05AtanDown ^ 2)) * q11EdgeS004G038082P05AtanH2)) = N3.frac (37644239148080971862559087739101703417880678248908411974308451814443753424027069936599216649563) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37644239148080971862559087739101703417880678248908411974308451814443753424027069936599216649563 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37644239148080971862559087739101703417880678248908411974308451814443753424027069936599216649563 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G038082P05AtanDown ^ 2)) * q11EdgeS004G038082P05AtanH2)) = q11EdgeS004G038082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082P05AtanDown ^ 2) 1 4 q11EdgeS004G038082P05AtanH2 q11EdgeS004G038082P05AtanH1 q11EdgeS004G038082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f94eb2eb2cd6217a : q11EdgeS004G038082P05AtanH0 = N3.frac (8532973582408381997057459435767604952333833861033261488417341293587500436942166205448715699282611826540332767519545533) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G038082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P05AtanH0_exact : hsum (-q11EdgeS004G038082P05AtanDown ^ 2) 0 6 = q11EdgeS004G038082P05AtanH0 := by
  have hBridge1 : q11EdgeS004G038082P05AtanDown = N3.frac (788160683) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (788160683 : Int) * (788160683 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (621197262227026489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G038082P05AtanDown * q11EdgeS004G038082P05AtanDown) = N3.frac (621197262227026489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P05AtanDown ^ 2) = (q11EdgeS004G038082P05AtanDown * q11EdgeS004G038082P05AtanDown) := pow_two q11EdgeS004G038082P05AtanDown
  have hBridge8 : (q11EdgeS004G038082P05AtanDown ^ 2) = N3.frac (621197262227026489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082P05AtanDown ^ 2)) = N3.frac (-621197262227026489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (621197262227026489) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082P05AtanH0 = N3.frac (8532973582408381997057459435767604952333833861033261488417341293587500436942166205448715699282611826540332767519545533) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_f94eb2eb2cd6217a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082P05AtanH1 = N3.frac (37644239148080971862559087739101703417880678248908411974308451814443753424027069936599216649563) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_615aa19e2156d575
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-621197262227026489 : Int) * (37644239148080971862559087739101703417880678248908411974308451814443753424027069936599216649563 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-23384498297407351720185919746412328747174726911805610210996769463684197698467585686336540902716921852606631274307 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G038082P05AtanDown ^ 2)) * q11EdgeS004G038082P05AtanH1) = N3.frac (-23384498297407351720185919746412328747174726911805610210996769463684197698467585686336540902716921852606631274307) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-23384498297407351720185919746412328747174726911805610210996769463684197698467585686336540902716921852606631274307 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8532973582408381997057459435767604952333833861033261488417341293587500436942166205448715699282611826540332767519545533 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G038082P05AtanDown ^ 2)) * q11EdgeS004G038082P05AtanH1)) = N3.frac (8532973582408381997057459435767604952333833861033261488417341293587500436942166205448715699282611826540332767519545533) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8532973582408381997057459435767604952333833861033261488417341293587500436942166205448715699282611826540332767519545533 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8532973582408381997057459435767604952333833861033261488417341293587500436942166205448715699282611826540332767519545533 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G038082P05AtanDown ^ 2)) * q11EdgeS004G038082P05AtanH1)) = q11EdgeS004G038082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082P05AtanDown ^ 2) 0 5 q11EdgeS004G038082P05AtanH1 q11EdgeS004G038082P05AtanH0 q11EdgeS004G038082P05AtanH1_exact hBridge33
theorem q11EdgeS004G038082P05AtanP0_exact : (q11EdgeS004G038082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G038082P05AtanP0 := by
  have hBridge1 : q11EdgeS004G038082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G038082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5945af8ec9ab0bd0 : q11EdgeS004G038082P05AtanP1 = N3.frac (621197262227026489) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G038082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P05AtanP1_exact : (q11EdgeS004G038082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G038082P05AtanP1 := by
  have hBridge1 : q11EdgeS004G038082P05AtanP1 = N3.frac (621197262227026489) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_5945af8ec9ab0bd0
  have hBridge2 : q11EdgeS004G038082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G038082P05AtanDown = N3.frac (788160683) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (788160683 : Int) * (788160683 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (621197262227026489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G038082P05AtanDown * q11EdgeS004G038082P05AtanDown) = N3.frac (621197262227026489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P05AtanDown ^ 2) = (q11EdgeS004G038082P05AtanDown * q11EdgeS004G038082P05AtanDown) := pow_two q11EdgeS004G038082P05AtanDown
  have hBridge10 : (q11EdgeS004G038082P05AtanDown ^ 2) = N3.frac (621197262227026489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (621197262227026489 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (621197262227026489 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082P05AtanP0 * (q11EdgeS004G038082P05AtanDown ^ 2)) = N3.frac (621197262227026489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (621197262227026489 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (621197262227026489 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082P05AtanP0 * (q11EdgeS004G038082P05AtanDown ^ 2)) = q11EdgeS004G038082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P05AtanDown ^ 2) 0 q11EdgeS004G038082P05AtanP0 q11EdgeS004G038082P05AtanP1 q11EdgeS004G038082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e15b7b7fb57d8c00 : q11EdgeS004G038082P05AtanP2 = N3.frac (385886038598353110788087262707667121) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G038082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P05AtanP2_exact : (q11EdgeS004G038082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G038082P05AtanP2 := by
  have hBridge1 : q11EdgeS004G038082P05AtanP2 = N3.frac (385886038598353110788087262707667121) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e15b7b7fb57d8c00
  have hBridge2 : q11EdgeS004G038082P05AtanP1 = N3.frac (621197262227026489) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_5945af8ec9ab0bd0
  have hBridge3 : q11EdgeS004G038082P05AtanDown = N3.frac (788160683) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (788160683 : Int) * (788160683 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (621197262227026489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G038082P05AtanDown * q11EdgeS004G038082P05AtanDown) = N3.frac (621197262227026489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P05AtanDown ^ 2) = (q11EdgeS004G038082P05AtanDown * q11EdgeS004G038082P05AtanDown) := pow_two q11EdgeS004G038082P05AtanDown
  have hBridge10 : (q11EdgeS004G038082P05AtanDown ^ 2) = N3.frac (621197262227026489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (621197262227026489 : Int) * (621197262227026489 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (385886038598353110788087262707667121 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082P05AtanP1 * (q11EdgeS004G038082P05AtanDown ^ 2)) = N3.frac (385886038598353110788087262707667121) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (385886038598353110788087262707667121 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (385886038598353110788087262707667121 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082P05AtanP1 * (q11EdgeS004G038082P05AtanDown ^ 2)) = q11EdgeS004G038082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P05AtanDown ^ 2) 1 q11EdgeS004G038082P05AtanP1 q11EdgeS004G038082P05AtanP2 q11EdgeS004G038082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_771a9c08590758dd : q11EdgeS004G038082P05AtanP3 = N3.frac (239711350708929622627845057735524996250765001861368169) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G038082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P05AtanP3_exact : (q11EdgeS004G038082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G038082P05AtanP3 := by
  have hBridge1 : q11EdgeS004G038082P05AtanP3 = N3.frac (239711350708929622627845057735524996250765001861368169) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_771a9c08590758dd
  have hBridge2 : q11EdgeS004G038082P05AtanP2 = N3.frac (385886038598353110788087262707667121) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e15b7b7fb57d8c00
  have hBridge3 : q11EdgeS004G038082P05AtanDown = N3.frac (788160683) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (788160683 : Int) * (788160683 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (621197262227026489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G038082P05AtanDown * q11EdgeS004G038082P05AtanDown) = N3.frac (621197262227026489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P05AtanDown ^ 2) = (q11EdgeS004G038082P05AtanDown * q11EdgeS004G038082P05AtanDown) := pow_two q11EdgeS004G038082P05AtanDown
  have hBridge10 : (q11EdgeS004G038082P05AtanDown ^ 2) = N3.frac (621197262227026489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (385886038598353110788087262707667121 : Int) * (621197262227026489 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (239711350708929622627845057735524996250765001861368169 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082P05AtanP2 * (q11EdgeS004G038082P05AtanDown ^ 2)) = N3.frac (239711350708929622627845057735524996250765001861368169) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (239711350708929622627845057735524996250765001861368169 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (239711350708929622627845057735524996250765001861368169 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082P05AtanP2 * (q11EdgeS004G038082P05AtanDown ^ 2)) = q11EdgeS004G038082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P05AtanDown ^ 2) 2 q11EdgeS004G038082P05AtanP2 q11EdgeS004G038082P05AtanP3 q11EdgeS004G038082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_746b8b352f01f4dc : q11EdgeS004G038082P05AtanP4 = N3.frac (148908034785129666852006547998834664897234015032256152093418158144428641) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G038082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P05AtanP4_exact : (q11EdgeS004G038082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G038082P05AtanP4 := by
  have hBridge1 : q11EdgeS004G038082P05AtanP4 = N3.frac (148908034785129666852006547998834664897234015032256152093418158144428641) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_746b8b352f01f4dc
  have hBridge2 : q11EdgeS004G038082P05AtanP3 = N3.frac (239711350708929622627845057735524996250765001861368169) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_771a9c08590758dd
  have hBridge3 : q11EdgeS004G038082P05AtanDown = N3.frac (788160683) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (788160683 : Int) * (788160683 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (621197262227026489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G038082P05AtanDown * q11EdgeS004G038082P05AtanDown) = N3.frac (621197262227026489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P05AtanDown ^ 2) = (q11EdgeS004G038082P05AtanDown * q11EdgeS004G038082P05AtanDown) := pow_two q11EdgeS004G038082P05AtanDown
  have hBridge10 : (q11EdgeS004G038082P05AtanDown ^ 2) = N3.frac (621197262227026489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (239711350708929622627845057735524996250765001861368169 : Int) * (621197262227026489 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (148908034785129666852006547998834664897234015032256152093418158144428641 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082P05AtanP3 * (q11EdgeS004G038082P05AtanDown ^ 2)) = N3.frac (148908034785129666852006547998834664897234015032256152093418158144428641) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (148908034785129666852006547998834664897234015032256152093418158144428641 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (148908034785129666852006547998834664897234015032256152093418158144428641 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082P05AtanP3 * (q11EdgeS004G038082P05AtanDown ^ 2)) = q11EdgeS004G038082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P05AtanDown ^ 2) 3 q11EdgeS004G038082P05AtanP3 q11EdgeS004G038082P05AtanP4 q11EdgeS004G038082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0cda2f9caf9eb4e8 : q11EdgeS004G038082P05AtanP5 = N3.frac (92501263532129375684596484498098402222034691574414947607233264018820796795957331277271449) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G038082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P05AtanP5_exact : (q11EdgeS004G038082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G038082P05AtanP5 := by
  have hBridge1 : q11EdgeS004G038082P05AtanP5 = N3.frac (92501263532129375684596484498098402222034691574414947607233264018820796795957331277271449) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0cda2f9caf9eb4e8
  have hBridge2 : q11EdgeS004G038082P05AtanP4 = N3.frac (148908034785129666852006547998834664897234015032256152093418158144428641) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_746b8b352f01f4dc
  have hBridge3 : q11EdgeS004G038082P05AtanDown = N3.frac (788160683) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (788160683 : Int) * (788160683 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (621197262227026489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G038082P05AtanDown * q11EdgeS004G038082P05AtanDown) = N3.frac (621197262227026489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P05AtanDown ^ 2) = (q11EdgeS004G038082P05AtanDown * q11EdgeS004G038082P05AtanDown) := pow_two q11EdgeS004G038082P05AtanDown
  have hBridge10 : (q11EdgeS004G038082P05AtanDown ^ 2) = N3.frac (621197262227026489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (148908034785129666852006547998834664897234015032256152093418158144428641 : Int) * (621197262227026489 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (92501263532129375684596484498098402222034691574414947607233264018820796795957331277271449 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082P05AtanP4 * (q11EdgeS004G038082P05AtanDown ^ 2)) = N3.frac (92501263532129375684596484498098402222034691574414947607233264018820796795957331277271449) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (92501263532129375684596484498098402222034691574414947607233264018820796795957331277271449 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (92501263532129375684596484498098402222034691574414947607233264018820796795957331277271449 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082P05AtanP4 * (q11EdgeS004G038082P05AtanDown ^ 2)) = q11EdgeS004G038082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P05AtanDown ^ 2) 4 q11EdgeS004G038082P05AtanP4 q11EdgeS004G038082P05AtanP5 q11EdgeS004G038082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_456fba28aa24f5d6 : q11EdgeS004G038082P05AtanP6 = N3.frac (57461531658699454292803782600480082924248873908019369169824062788203714372509982275036629263261460566412561) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G038082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P05AtanP6_exact : (q11EdgeS004G038082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G038082P05AtanP6 := by
  have hBridge1 : q11EdgeS004G038082P05AtanP6 = N3.frac (57461531658699454292803782600480082924248873908019369169824062788203714372509982275036629263261460566412561) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_456fba28aa24f5d6
  have hBridge2 : q11EdgeS004G038082P05AtanP5 = N3.frac (92501263532129375684596484498098402222034691574414947607233264018820796795957331277271449) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0cda2f9caf9eb4e8
  have hBridge3 : q11EdgeS004G038082P05AtanDown = N3.frac (788160683) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (788160683 : Int) * (788160683 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (621197262227026489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G038082P05AtanDown * q11EdgeS004G038082P05AtanDown) = N3.frac (621197262227026489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P05AtanDown ^ 2) = (q11EdgeS004G038082P05AtanDown * q11EdgeS004G038082P05AtanDown) := pow_two q11EdgeS004G038082P05AtanDown
  have hBridge10 : (q11EdgeS004G038082P05AtanDown ^ 2) = N3.frac (621197262227026489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (92501263532129375684596484498098402222034691574414947607233264018820796795957331277271449 : Int) * (621197262227026489 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (57461531658699454292803782600480082924248873908019369169824062788203714372509982275036629263261460566412561 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082P05AtanP5 * (q11EdgeS004G038082P05AtanDown ^ 2)) = N3.frac (57461531658699454292803782600480082924248873908019369169824062788203714372509982275036629263261460566412561) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (57461531658699454292803782600480082924248873908019369169824062788203714372509982275036629263261460566412561 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (57461531658699454292803782600480082924248873908019369169824062788203714372509982275036629263261460566412561 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082P05AtanP5 * (q11EdgeS004G038082P05AtanDown ^ 2)) = q11EdgeS004G038082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P05AtanDown ^ 2) 5 q11EdgeS004G038082P05AtanP5 q11EdgeS004G038082P05AtanP6 q11EdgeS004G038082P05AtanP5_exact hBridge19
def q11EdgeS004G038082P05AtanSeries : QI := ⟨((6605994235170020424677378897835651319553408519735029328093432380745111729651134417858293186094498150587301940792131364472608246668103694308367851374157 : Rat) / (45045 * 2 ^ 494)), ((6605994237265409246174698090462799791053444774258029838524853959204532520388984593971157866789984516549367061157438103352422024790335403597665617263027 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS004G038082P05AtanShifted : QI := ⟨((142018414823961578360272061993902105158188713725413411442176372786445240978790841231465435640839460676802764642289797846774634891217487532592654389818086719291647611581 : Rat) / (4295825958251953125 * 2 ^ 494)), ((142018414824161410210686454805350707853520803462743894694700524621269047240880894299488034989896478975825512321362714330724012685015857853379376764284143971475334081859 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G038082P05AtanPositive : QI := ⟨((142018414823961578360272061993902105158188713725413411442176372786445240978790841231465435640839460676802764642289797846774634891217487532592654389818086719291647611581 : Rat) / (4295825958251953125 * 2 ^ 494)), ((142018414824161410210686454805350707853520803462743894694700524621269047240880894299488034989896478975825512321362714330724012685015857853379376764284143971475334081859 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G038082P05AtanValue : QI := ⟨((710689585697 : Rat) / 1099511627776), ((710689585699 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_d223ccfcaa1705c6 : q11EdgeS004G038082P05AtanSeries.lo = N3.frac (6605994235170020424677378897835651319553408519735029328093432380745111729651134417858293186094498150587301940792131364472608246668103694308367851374157) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G038082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_19dbc1a28d567001 : q11EdgeS004G038082P05AtanSeries.hi = N3.frac (6605994237265409246174698090462799791053444774258029838524853959204532520388984593971157866789984516549367061157438103352422024790335403597665617263027) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G038082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P05AtanSeries_exact : atser q11EdgeS004G038082P05AtanRatio = q11EdgeS004G038082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G038082P05AtanRatio q11EdgeS004G038082P05AtanDown q11EdgeS004G038082P05AtanUp q11EdgeS004G038082P05AtanH0 q11EdgeS004G038082P05AtanP6 q11EdgeS004G038082P05AtanSeries
    q11EdgeS004G038082P05AtanDown_exact q11EdgeS004G038082P05AtanUp_exact q11EdgeS004G038082P05AtanH0_exact q11EdgeS004G038082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082P05AtanDown = N3.frac (788160683) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G038082P05AtanUp = N3.frac (3152642733) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G038082P05AtanH0 = N3.frac (8532973582408381997057459435767604952333833861033261488417341293587500436942166205448715699282611826540332767519545533) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_f94eb2eb2cd6217a
  have hBridge7 : q11EdgeS004G038082P05AtanP6 = N3.frac (57461531658699454292803782600480082924248873908019369169824062788203714372509982275036629263261460566412561) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_456fba28aa24f5d6
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (788160683 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 788160683 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G038082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (788160683 : Int) * (8532973582408381997057459435767604952333833861033261488417341293587500436942166205448715699282611826540332767519545533 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (6725354286731947139725711219139390148505616939920502460428608302998027864643136147985978087019405947229906201095485223138879039 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G038082P05AtanDown * q11EdgeS004G038082P05AtanH0) = N3.frac (6725354286731947139725711219139390148505616939920502460428608302998027864643136147985978087019405947229906201095485223138879039) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (788160683 : Int) * (57461531658699454292803782600480082924248873908019369169824062788203714372509982275036629263261460566412561 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (45288920038346684787143511279377898285472629721325425182117676316985523862974384054210763570149939567601290937539163 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G038082P05AtanDown * q11EdgeS004G038082P05AtanP6) = N3.frac (45288920038346684787143511279377898285472629721325425182117676316985523862974384054210763570149939567601290937539163) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (45288920038346684787143511279377898285472629721325425182117676316985523862974384054210763570149939567601290937539163 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (45288920038346684787143511279377898285472629721325425182117676316985523862974384054210763570149939567601290937539163 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G038082P05AtanDown * q11EdgeS004G038082P05AtanP6) / (13 : Rat)) = N3.frac (45288920038346684787143511279377898285472629721325425182117676316985523862974384054210763570149939567601290937539163) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((6725354286731947139725711219139390148505616939920502460428608302998027864643136147985978087019405947229906201095485223138879039 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (45288920038346684787143511279377898285472629721325425182117676316985523862974384054210763570149939567601290937539163 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (6605994235170020424677378897835651319553408519735029328093432380745111729651134417858293186094498150587301940792131364472608246668103694308367851374157 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G038082P05AtanDown * q11EdgeS004G038082P05AtanH0) - ((q11EdgeS004G038082P05AtanDown * q11EdgeS004G038082P05AtanP6) / (13 : Rat))) = N3.frac (6605994235170020424677378897835651319553408519735029328093432380745111729651134417858293186094498150587301940792131364472608246668103694308367851374157) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((6725354286731947139725711219139390148505616939920502460428608302998027864643136147985978087019405947229906201095485223138879039 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (45288920038346684787143511279377898285472629721325425182117676316985523862974384054210763570149939567601290937539163 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (6605994235170020424677378897835965171769274262260604232626598469580230054975103203054805261591374860267672353273627045064149385749307171254564997773747 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G038082P05AtanDown * q11EdgeS004G038082P05AtanH0) + ((q11EdgeS004G038082P05AtanDown * q11EdgeS004G038082P05AtanP6) / (13 : Rat))) = N3.frac (6605994235170020424677378897835965171769274262260604232626598469580230054975103203054805261591374860267672353273627045064149385749307171254564997773747) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((3152642733 : Int) * 274877906944 - (788160683 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS004G038082P05AtanUp - q11EdgeS004G038082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((6605994235170020424677378897835965171769274262260604232626598469580230054975103203054805261591374860267672353273627045064149385749307171254564997773747 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (6605994237265409246174698090462799791053444774258029838524853959204532520388984593971157866789984516549367061157438103352422024790335403597665617263027 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G038082P05AtanDown * q11EdgeS004G038082P05AtanH0) + ((q11EdgeS004G038082P05AtanDown * q11EdgeS004G038082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G038082P05AtanUp - q11EdgeS004G038082P05AtanDown)) = N3.frac (6605994237265409246174698090462799791053444774258029838524853959204532520388984593971157866789984516549367061157438103352422024790335403597665617263027) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G038082P05AtanSeries.lo = N3.frac (6605994235170020424677378897835651319553408519735029328093432380745111729651134417858293186094498150587301940792131364472608246668103694308367851374157) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d223ccfcaa1705c6
  have hBridge52 : q11EdgeS004G038082P05AtanSeries.hi = N3.frac (6605994237265409246174698090462799791053444774258029838524853959204532520388984593971157866789984516549367061157438103352422024790335403597665617263027) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_19dbc1a28d567001
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (6605994235170020424677378897835651319553408519735029328093432380745111729651134417858293186094498150587301940792131364472608246668103694308367851374157 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (6605994235170020424677378897835651319553408519735029328093432380745111729651134417858293186094498150587301940792131364472608246668103694308367851374157 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G038082P05AtanDown * q11EdgeS004G038082P05AtanH0) - ((q11EdgeS004G038082P05AtanDown * q11EdgeS004G038082P05AtanP6) / (13 : Rat))) = q11EdgeS004G038082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (6605994237265409246174698090462799791053444774258029838524853959204532520388984593971157866789984516549367061157438103352422024790335403597665617263027 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (6605994237265409246174698090462799791053444774258029838524853959204532520388984593971157866789984516549367061157438103352422024790335403597665617263027 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G038082P05AtanDown * q11EdgeS004G038082P05AtanH0) + ((q11EdgeS004G038082P05AtanDown * q11EdgeS004G038082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G038082P05AtanUp - q11EdgeS004G038082P05AtanDown)) = q11EdgeS004G038082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0764c2f26f01d856 : q11EdgeS004G038082P05AtanShifted.lo = N3.frac (142018414823961578360272061993902105158188713725413411442176372786445240978790841231465435640839460676802764642289797846774634891217487532592654389818086719291647611581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G038082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_beb094f297766491 : q11EdgeS004G038082P05AtanShifted.hi = N3.frac (142018414824161410210686454805350707853520803462743894694700524621269047240880894299488034989896478975825512321362714330724012685015857853379376764284143971475334081859) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G038082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P05AtanShifted_exact : atanS q11EdgeS004G038082P05AtanReduced = q11EdgeS004G038082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G038082P05AtanReduced q11EdgeS004G038082P05AtanRatio q11EdgeS004G038082P05AtanIndex q11EdgeS004G038082P05AtanSeries q11EdgeS004G038082P05AtanShifted
    q11EdgeS004G038082P05AtanIndex_exact q11EdgeS004G038082P05AtanRatio_exact q11EdgeS004G038082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G038082P05AtanSeries.lo = N3.frac (6605994235170020424677378897835651319553408519735029328093432380745111729651134417858293186094498150587301940792131364472608246668103694308367851374157) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d223ccfcaa1705c6
  have hBridge9 : q11EdgeS004G038082P05AtanSeries.hi = N3.frac (6605994237265409246174698090462799791053444774258029838524853959204532520388984593971157866789984516549367061157438103352422024790335403597665617263027) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_19dbc1a28d567001
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (6605994235170020424677378897835651319553408519735029328093432380745111729651134417858293186094498150587301940792131364472608246668103694308367851374157 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (142018414823961578360272061993902105158188713725413411442176372786445240978790841231465435640839460676802764642289797846774634891217487532592654389818086719291647611581 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G038082P05AtanSeries.lo) = N3.frac (142018414823961578360272061993902105158188713725413411442176372786445240978790841231465435640839460676802764642289797846774634891217487532592654389818086719291647611581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (6605994237265409246174698090462799791053444774258029838524853959204532520388984593971157866789984516549367061157438103352422024790335403597665617263027 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (142018414824161410210686454805350707853520803462743894694700524621269047240880894299488034989896478975825512321362714330724012685015857853379376764284143971475334081859 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G038082P05AtanSeries.hi) = N3.frac (142018414824161410210686454805350707853520803462743894694700524621269047240880894299488034989896478975825512321362714330724012685015857853379376764284143971475334081859) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G038082P05AtanShifted.lo = N3.frac (142018414823961578360272061993902105158188713725413411442176372786445240978790841231465435640839460676802764642289797846774634891217487532592654389818086719291647611581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0764c2f26f01d856
  have hBridge21 : q11EdgeS004G038082P05AtanShifted.hi = N3.frac (142018414824161410210686454805350707853520803462743894694700524621269047240880894299488034989896478975825512321362714330724012685015857853379376764284143971475334081859) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_beb094f297766491
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (142018414823961578360272061993902105158188713725413411442176372786445240978790841231465435640839460676802764642289797846774634891217487532592654389818086719291647611581 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (142018414823961578360272061993902105158188713725413411442176372786445240978790841231465435640839460676802764642289797846774634891217487532592654389818086719291647611581 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G038082P05AtanSeries.lo) = q11EdgeS004G038082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (142018414824161410210686454805350707853520803462743894694700524621269047240880894299488034989896478975825512321362714330724012685015857853379376764284143971475334081859 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (142018414824161410210686454805350707853520803462743894694700524621269047240880894299488034989896478975825512321362714330724012685015857853379376764284143971475334081859 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G038082P05AtanSeries.hi) = q11EdgeS004G038082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G038082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_da09f819881eacaf : q11EdgeS004G038082P05AtanPositive.lo = N3.frac (142018414823961578360272061993902105158188713725413411442176372786445240978790841231465435640839460676802764642289797846774634891217487532592654389818086719291647611581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G038082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_751928695b580e9c : q11EdgeS004G038082P05AtanPositive.hi = N3.frac (142018414824161410210686454805350707853520803462743894694700524621269047240880894299488034989896478975825512321362714330724012685015857853379376764284143971475334081859) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G038082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P05AtanPositive_exact : atanP q11EdgeS004G038082P05AtanMagnitude = q11EdgeS004G038082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G038082P05AtanMagnitude q11EdgeS004G038082P05AtanReduced q11EdgeS004G038082P05AtanShifted q11EdgeS004G038082P05AtanPositive
    q11EdgeS004G038082P05AtanReduced_exact q11EdgeS004G038082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082P05AtanMagnitude = N3.frac (110901654243187892053) (146988931885000000000) := rfl
  have hInt5 : 0 < (146988931885000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 146988931884999999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (110901654243187892053 : Int) * 1 ≤ (1 : Int) * 146988931885000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36087277641812107947 rfl
  have hBridge8 : q11EdgeS004G038082P05AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G038082P05AtanShifted.lo = N3.frac (142018414823961578360272061993902105158188713725413411442176372786445240978790841231465435640839460676802764642289797846774634891217487532592654389818086719291647611581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0764c2f26f01d856
  have hBridge10 : q11EdgeS004G038082P05AtanShifted.hi = N3.frac (142018414824161410210686454805350707853520803462743894694700524621269047240880894299488034989896478975825512321362714330724012685015857853379376764284143971475334081859) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_beb094f297766491
  have hBridge11 : q11EdgeS004G038082P05AtanPositive.lo = N3.frac (142018414823961578360272061993902105158188713725413411442176372786445240978790841231465435640839460676802764642289797846774634891217487532592654389818086719291647611581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_da09f819881eacaf
  have hBridge12 : q11EdgeS004G038082P05AtanPositive.hi = N3.frac (142018414824161410210686454805350707853520803462743894694700524621269047240880894299488034989896478975825512321362714330724012685015857853379376764284143971475334081859) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_751928695b580e9c
  have hInt13 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (142018414823961578360272061993902105158188713725413411442176372786445240978790841231465435640839460676802764642289797846774634891217487532592654389818086719291647611581 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (142018414823961578360272061993902105158188713725413411442176372786445240978790841231465435640839460676802764642289797846774634891217487532592654389818086719291647611581 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G038082P05AtanShifted.lo = q11EdgeS004G038082P05AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (142018414824161410210686454805350707853520803462743894694700524621269047240880894299488034989896478975825512321362714330724012685015857853379376764284143971475334081859 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (142018414824161410210686454805350707853520803462743894694700524621269047240880894299488034989896478975825512321362714330724012685015857853379376764284143971475334081859 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G038082P05AtanShifted.hi = q11EdgeS004G038082P05AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G038082P05AtanValue_exact : atanI q11EdgeS004G038082P05AtanArgument = q11EdgeS004G038082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G038082P05AtanArgument q11EdgeS004G038082P05AtanMagnitude q11EdgeS004G038082P05AtanPositive q11EdgeS004G038082P05AtanValue
    q11EdgeS004G038082P05AtanMagnitude_exact q11EdgeS004G038082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082P05AtanArgument = N3.frac (110901654243187892053) (146988931885000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (146988931885000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 146988931884999999999 rfl
  have hInt7 : (0 : Int) * 146988931885000000000 ≤ (110901654243187892053 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 110901654243187892053 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G038082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G038082P05AtanPositive.lo = N3.frac (142018414823961578360272061993902105158188713725413411442176372786445240978790841231465435640839460676802764642289797846774634891217487532592654389818086719291647611581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_da09f819881eacaf
  have hBridge10 : q11EdgeS004G038082P05AtanPositive.hi = N3.frac (142018414824161410210686454805350707853520803462743894694700524621269047240880894299488034989896478975825512321362714330724012685015857853379376764284143971475334081859) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_751928695b580e9c
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (710689585697 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (142018414823961578360272061993902105158188713725413411442176372786445240978790841231465435640839460676802764642289797846774634891217487532592654389818086719291647611581 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 47028183013758763749874891675309445950266640460826162662108058377269456958600134213249030203190725544988726887334672139209644288330145385754499238287047090407898873856 rfl
  have hInt13 : (142018414823961578360272061993902105158188713725413411442176372786445240978790841231465435640839460676802764642289797846774634891217487532592654389818086719291647611581 : Int) * 1099511627776 < ((710689585697 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 172689259875278533222912682099742391928554614752210752166721199820113152377550400721624701691332705456408779538233704936298877687409762132404627289712952909592101126143 rfl
  have hBridge14 : (rdn q11EdgeS004G038082P05AtanPositive.lo) = N3.frac (710689585697) 1099511627776 := root129_rdn_cert (710689585697 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((710689585699 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (142018414824161410210686454805350707853520803462743894694700524621269047240880894299488034989896478975825512321362714330724012685015857853379376764284143971475334081859 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 47028183255340647031613516005544592051389299095326292494179105566583176342200663114735498904187305213179674324649250305334951656846644744569800919581888578199522115583 rfl
  have hInt17 : (142018414824161410210686454805350707853520803462743894694700524621269047240880894299488034989896478975825512321362714330724012685015857853379376764284143971475334081859 : Int) * 1099511627776 ≤ (710689585699 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 172689259633696649941174057769507245827431956117710622334650152630799432993949871820138232990336125788217832100919126770173570318893262773589325608418111421800477884416 rfl
  have hBridge18 : (rup q11EdgeS004G038082P05AtanPositive.hi) = N3.frac (710689585699) 1099511627776 := root129_rup_cert (710689585699 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G038082P05AtanValue.lo = N3.frac (710689585697) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G038082P05AtanValue.hi = N3.frac (710689585699) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (710689585697 : Int) * 1099511627776 = (710689585697 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G038082P05AtanPositive.lo) = q11EdgeS004G038082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (710689585699 : Int) * 1099511627776 = (710689585699 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G038082P05AtanPositive.hi) = q11EdgeS004G038082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G038082P05 : EV := ⟨⟨((105508543799 : Rat) / 1099511627776), ((105508543803 : Rat) / 1099511627776)⟩, ⟨((583796026597 : Rat) / 2199023255552), ((583796026599 : Rat) / 2199023255552)⟩, ⟨((710689585697 : Rat) / 1099511627776), ((710689585699 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G038082P05AtU_exact : edge q11EdgeS004G038082P05U q11EdgeS004G038082Y = q11EdgeS004G038082P05 := by
  refine q11Edge082_exact q11EdgeS004G038082P05U q11EdgeS004G038082Y q11EdgeS004G038082P05LogArgument q11EdgeS004G038082P05AtanArgument q11EdgeS004G038082P05LogValue q11EdgeS004G038082P05AtanValue q11EdgeS004G038082P05
    q11EdgeS004G038082P05LogArgument_exact q11EdgeS004G038082P05AtanArgument_exact q11EdgeS004G038082P05LogValue_exact q11EdgeS004G038082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082P05U = N3.frac (110901654243187892053) (141200103157249422500) := rfl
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
  have hInt18 : (0 : Int) * 141200103157249422500 ≤ (110901654243187892053 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 110901654243187892053 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G038082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (56480041262899769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56480041262899768 rfl
  have hInt22 : (0 : Int) * 56480041262899769 ≤ (58795572754000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58795572754000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G038082P05LogValue.lo = N3.frac (583796026597) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G038082P05LogValue.hi = N3.frac (583796026599) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (583796026597 : Int) * (2199023255552 : Int) = (583796026597 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P05LogValue.lo) = N3.frac (583796026597) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (583796026599 : Int) * (2199023255552 : Int) = (583796026599 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P05LogValue.hi) = N3.frac (583796026599) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G038082P05AtanValue.lo = N3.frac (710689585697) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G038082P05AtanValue.hi = N3.frac (710689585699) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((583796026597 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1615227228955 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1615227228955) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (141200103157249422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (62100462105826571771124383744000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (110901654243187892053 : Int) * (-1615227228955 : Int) * (62100462105826571771124383744000 : Int) = (-35826274333949979313234971198923 : Int) * 141200103157249422500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G038082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P05LogValue.lo) - (1 : Rat))) = N3.frac (-35826274333949979313234971198923) (62100462105826571771124383744000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (56480041262899769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (485159860201770091961909248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (58795572754000000 : Int) * (710689585697 : Int) * (485159860201770091961909248 : Int) = (326448447198110010152640625 : Int) * 56480041262899769 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G038082Y * q11EdgeS004G038082P05AtanValue.lo) = N3.frac (326448447198110010152640625) (485159860201770091961909248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (62100462105826571771124383744000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (485159860201770091961909248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (62100462105826571771124383744000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-35826274333949979313234971198923 : Int) * 485159860201770091961909248 + (326448447198110010152640625 : Int) * 62100462105826571771124383744000) * (62100462105826571771124383744000 : Int) = (5959126907408101986303028801077 : Int) * 62100462105826571771124383744000 * 485159860201770091961909248 := rfl
  have hBridge57 : ((q11EdgeS004G038082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082P05AtanValue.lo)) = N3.frac (5959126907408101986303028801077) (62100462105826571771124383744000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((583796026599 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1615227228953 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1615227228953) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (141200103157249422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (310502310529132858855621918720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (110901654243187892053 : Int) * (-1615227228953 : Int) * (310502310529132858855621918720000 : Int) = (-179131371669528093257688480210509 : Int) * 141200103157249422500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G038082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P05LogValue.hi) - (1 : Rat))) = N3.frac (-179131371669528093257688480210509) (310502310529132858855621918720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (56480041262899769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (485159860201770091961909248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (58795572754000000 : Int) * (710689585699 : Int) * (485159860201770091961909248 : Int) = (326448447199028690976921875 : Int) * 56480041262899769 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G038082Y * q11EdgeS004G038082P05AtanValue.hi) = N3.frac (326448447199028690976921875) (485159860201770091961909248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (310502310529132858855621918720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (485159860201770091961909248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (310502310529132858855621918720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-179131371669528093257688480210509 : Int) * 485159860201770091961909248 + (326448447199028690976921875 : Int) * 310502310529132858855621918720000) * (310502310529132858855621918720000 : Int) = (29795634537850268967541519789491 : Int) * 310502310529132858855621918720000 * 485159860201770091961909248 := rfl
  have hBridge77 : ((q11EdgeS004G038082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082P05AtanValue.hi)) = N3.frac (29795634537850268967541519789491) (310502310529132858855621918720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (62100462105826571771124383744000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (105508543799 : Int) * 62100462105826571771124383744000 ≤ (5959126907408101986303028801077 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57300427278968007740474368458752 rfl
  have hInt80 : (5959126907408101986303028801077 : Int) * 1099511627776 < ((105508543799 : Int)+1) * 62100462105826571771124383744000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4800034826858564030650015285247 rfl
  have hBridge81 : (rdn ((q11EdgeS004G038082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082P05AtanValue.lo))) = N3.frac (105508543799) 1099511627776 := root129_rdn_cert (105508543799 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (310502310529132858855621918720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((105508543803 : Int)-1) * 310502310529132858855621918720000 < (29795634537850268967541519789491 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 245334680615126527387762495062015 rfl
  have hInt84 : (29795634537850268967541519789491 : Int) * 1099511627776 ≤ (105508543803 : Int) * 310502310529132858855621918720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65167629914006331467859423657984 rfl
  have hBridge85 : (rup ((q11EdgeS004G038082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082P05AtanValue.hi))) = N3.frac (105508543803) 1099511627776 := root129_rup_cert (105508543803 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G038082P05.g.lo = N3.frac (105508543799) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (105508543799 : Int) * 1099511627776 = (105508543799 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G038082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082P05AtanValue.lo))) = q11EdgeS004G038082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G038082P05.g.hi = N3.frac (105508543803) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (105508543803 : Int) * 1099511627776 = (105508543803 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G038082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082P05AtanValue.hi))) = q11EdgeS004G038082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G038082P05.l.lo = N3.frac (583796026597) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (583796026597 : Int) * 2199023255552 = (583796026597 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P05LogValue.lo) = q11EdgeS004G038082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G038082P05.l.hi = N3.frac (583796026599) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (583796026599 : Int) * 2199023255552 = (583796026599 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P05LogValue.hi) = q11EdgeS004G038082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G038082P05.a.lo = N3.frac (710689585697) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (710689585697 : Int) * 1099511627776 = (710689585697 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G038082P05AtanValue.lo = q11EdgeS004G038082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G038082P05.a.hi = N3.frac (710689585699) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (710689585699 : Int) * 1099511627776 = (710689585699 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G038082P05AtanValue.hi = q11EdgeS004G038082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G038082P05_exact : edge (q11EdgeS004G038082X - pinnedEdge 5) q11EdgeS004G038082Y = q11EdgeS004G038082P05 := by
  rw [q11EdgeS004G038082P05U_exact]
  exact q11EdgeS004G038082P05AtU_exact

end Li2Lean.P0.Q11Data
end
