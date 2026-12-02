/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G013.Coordinates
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
def q11EdgeS003G013082E0U : Rat := ((3005492814552340495489 : Rat) / 1266692313233418805000)
def q11EdgeS003G013082E0LogArgument : Rat := ((9142407258109963820577482855049034029349121 : Rat) / 1604509416404629581060776268527628025000000)
def q11EdgeS003G013082E0AtanArgument : Rat := ((3005492814552340495489 : Rat) / 330787242475000000000)
theorem q11EdgeS003G013082E0U_exact : q11EdgeS003G013082X = q11EdgeS003G013082E0U := by
  have hBridge1 : q11EdgeS003G013082X = N3.frac (3005492814552340495489) (1266692313233418805000) := rfl
  have hBridge2 : q11EdgeS003G013082E0U = N3.frac (3005492814552340495489) (1266692313233418805000) := rfl
  have hInt3 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3005492814552340495489 : Int) * 1266692313233418805000 = (3005492814552340495489 : Int) * 1266692313233418805000 := rfl
  have hBridge6 : q11EdgeS003G013082X = q11EdgeS003G013082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS003G013082E0LogArgument_exact : q11EdgeS003G013082E0U ^ 2 + q11EdgeS003G013082Y ^ 2 = q11EdgeS003G013082E0LogArgument := by
  have hBridge1 : q11EdgeS003G013082E0U = N3.frac (3005492814552340495489) (1266692313233418805000) := rfl
  have hInt2 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3005492814552340495489 : Int) * (3005492814552340495489 : Int) * (1604509416404629581060776268527628025000000 : Int) = (9032987058325749376451857855049034029349121 : Int) * 1266692313233418805000 * 1266692313233418805000 := rfl
  have hBridge6 : (q11EdgeS003G013082E0U * q11EdgeS003G013082E0U) = N3.frac (9032987058325749376451857855049034029349121) (1604509416404629581060776268527628025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082E0U ^ 2) = (q11EdgeS003G013082E0U * q11EdgeS003G013082E0U) := pow_two q11EdgeS003G013082E0U
  have hBridge8 : (q11EdgeS003G013082E0U ^ 2) = N3.frac (9032987058325749376451857855049034029349121) (1604509416404629581060776268527628025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082Y = N3.frac (66157448495000000) (253338462646683761) := rfl
  have hInt10 : (253338462646683761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (253338462646683761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (64180376656185183242431050741105121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (66157448495000000 : Int) * (66157448495000000 : Int) * (64180376656185183242431050741105121 : Int) = (4376807991368577765025000000000000 : Int) * 253338462646683761 * 253338462646683761 := rfl
  have hBridge14 : (q11EdgeS003G013082Y * q11EdgeS003G013082Y) = N3.frac (4376807991368577765025000000000000) (64180376656185183242431050741105121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G013082Y ^ 2) = (q11EdgeS003G013082Y * q11EdgeS003G013082Y) := pow_two q11EdgeS003G013082Y
  have hBridge16 : (q11EdgeS003G013082Y ^ 2) = N3.frac (4376807991368577765025000000000000) (64180376656185183242431050741105121) := hBridge15.trans hBridge14
  have hInt17 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (64180376656185183242431050741105121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((9032987058325749376451857855049034029349121 : Int) * 64180376656185183242431050741105121 + (4376807991368577765025000000000000 : Int) * 1604509416404629581060776268527628025000000) * (1604509416404629581060776268527628025000000 : Int) = (9142407258109963820577482855049034029349121 : Int) * 1604509416404629581060776268527628025000000 * 64180376656185183242431050741105121 := rfl
  have hBridge21 : ((q11EdgeS003G013082E0U ^ 2) + (q11EdgeS003G013082Y ^ 2)) = N3.frac (9142407258109963820577482855049034029349121) (1604509416404629581060776268527628025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G013082E0LogArgument = N3.frac (9142407258109963820577482855049034029349121) (1604509416404629581060776268527628025000000) := rfl
  have hInt23 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9142407258109963820577482855049034029349121 : Int) * 1604509416404629581060776268527628025000000 = (9142407258109963820577482855049034029349121 : Int) * 1604509416404629581060776268527628025000000 := rfl
  have hBridge26 : ((q11EdgeS003G013082E0U ^ 2) + (q11EdgeS003G013082Y ^ 2)) = q11EdgeS003G013082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G013082E0AtanArgument_exact : q11EdgeS003G013082E0U / q11EdgeS003G013082Y = q11EdgeS003G013082E0AtanArgument := by
  have hBridge1 : q11EdgeS003G013082E0U = N3.frac (3005492814552340495489) (1266692313233418805000) := rfl
  have hBridge2 : q11EdgeS003G013082Y = N3.frac (66157448495000000) (253338462646683761) := rfl
  have hInt3 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (253338462646683761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (330787242475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (66157448495000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3005492814552340495489 : Int) * 253338462646683761 * (330787242475000000000 : Int) = (3005492814552340495489 : Int) * 1266692313233418805000 * (66157448495000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G013082E0U / q11EdgeS003G013082Y) = N3.frac (3005492814552340495489) (330787242475000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G013082E0AtanArgument = N3.frac (3005492814552340495489) (330787242475000000000) := rfl
  have hInt10 : (330787242475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (330787242475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3005492814552340495489 : Int) * 330787242475000000000 = (3005492814552340495489 : Int) * 330787242475000000000 := rfl
  have hBridge13 : (q11EdgeS003G013082E0U / q11EdgeS003G013082Y) = q11EdgeS003G013082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G013082E0LogK : Int := 3
def q11EdgeS003G013082E0LogDown : Rat := ((391559835337 : Rat) / 549755813888)
def q11EdgeS003G013082E0LogUp : Rat := ((783119670675 : Rat) / 1099511627776)
def q11EdgeS003G013082E0LogY : Rat := ((-158195978551 : Rat) / 941315649225)
theorem q11EdgeS003G013082E0LogK_exact : logRed q11EdgeS003G013082E0LogArgument = q11EdgeS003G013082E0LogK := by
  have hBridge1 : q11EdgeS003G013082E0LogArgument = N3.frac (9142407258109963820577482855049034029349121) (1604509416404629581060776268527628025000000) := rfl
  have hInt2 : (1604509416404629581060776268527628025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (370950305505373910142880694657452218057281 : Int) * 9142407258109963820577482855049034029349121 + (-2113654635352536763998649470848511824000301 : Int) * 1604509416404629581060776268527628025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G013082E0LogArgument.num = (9142407258109963820577482855049034029349121 : Int) ∧ q11EdgeS003G013082E0LogArgument.den = (1604509416404629581060776268527628025000000 : Nat) := N3.canonical hInt2 (370950305505373910142880694657452218057281) (-2113654635352536763998649470848511824000301) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 9142407258109963820577482855049034029349121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (9142407258109963820577482855049034029349121 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 9142407258109963820577482855049034029349121 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1604509416404629581060776268527628025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1604509416404629581060776268527628025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1604509416404629581060776268527628025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6418037665618518324243105074110512100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9142407258109963820577482855049034029349121 : Int) * 1 * (6418037665618518324243105074110512100000000 : Int) = (9142407258109963820577482855049034029349121 : Int) * 1604509416404629581060776268527628025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G013082E0LogArgument / pow2z (2 : Int)) = N3.frac (9142407258109963820577482855049034029349121) (6418037665618518324243105074110512100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (6418037665618518324243105074110512100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6418037665618518324243105074110512099999999 rfl
  have hInt41 : (4 : Int) * 6418037665618518324243105074110512100000000 < (9142407258109963820577482855049034029349121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1755071111855818164760028268705053688047362 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G013082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G013082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G013082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 9142407258109963820577482855049034029349121 : Int) - (Nat.log2 1604509416404629581060776268527628025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G013082E0LogArgument (2) he hBridge42
theorem q11EdgeS003G013082E0LogDown_exact : rdn (q11EdgeS003G013082E0LogArgument / pow2z q11EdgeS003G013082E0LogK) = q11EdgeS003G013082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G013082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G013082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G013082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082E0LogArgument = N3.frac (9142407258109963820577482855049034029349121) (1604509416404629581060776268527628025000000) := rfl
  have hInt10 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12836075331237036648486210148221024200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9142407258109963820577482855049034029349121 : Int) * 1 * (12836075331237036648486210148221024200000000 : Int) = (9142407258109963820577482855049034029349121 : Int) * 1604509416404629581060776268527628025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082E0LogArgument / pow2z q11EdgeS003G013082E0LogK) = N3.frac (9142407258109963820577482855049034029349121) (12836075331237036648486210148221024200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12836075331237036648486210148221024200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (783119670674 : Int) * 12836075331237036648486210148221024200000000 ≤ (9142407258109963820577482855049034029349121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10599692373426586382490067439083877704784896 rfl
  have hInt18 : (9142407258109963820577482855049034029349121 : Int) * 1099511627776 < ((783119670674 : Int)+1) * 12836075331237036648486210148221024200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2236382957810450265996142709137146495215103 rfl
  have hBridge19 : (rdn (q11EdgeS003G013082E0LogArgument / pow2z q11EdgeS003G013082E0LogK)) = N3.frac (783119670674) 1099511627776 := root129_rdn_cert (783119670674 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G013082E0LogDown = N3.frac (391559835337) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (783119670674 : Int) * 549755813888 = (391559835337 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G013082E0LogArgument / pow2z q11EdgeS003G013082E0LogK)) = q11EdgeS003G013082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G013082E0LogUp_exact : rup (q11EdgeS003G013082E0LogArgument / pow2z q11EdgeS003G013082E0LogK) = q11EdgeS003G013082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G013082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G013082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G013082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082E0LogArgument = N3.frac (9142407258109963820577482855049034029349121) (1604509416404629581060776268527628025000000) := rfl
  have hInt10 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12836075331237036648486210148221024200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9142407258109963820577482855049034029349121 : Int) * 1 * (12836075331237036648486210148221024200000000 : Int) = (9142407258109963820577482855049034029349121 : Int) * 1604509416404629581060776268527628025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082E0LogArgument / pow2z q11EdgeS003G013082E0LogK) = N3.frac (9142407258109963820577482855049034029349121) (12836075331237036648486210148221024200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12836075331237036648486210148221024200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((783119670675 : Int)-1) * 12836075331237036648486210148221024200000000 < (9142407258109963820577482855049034029349121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10599692373426586382490067439083877704784895 rfl
  have hInt18 : (9142407258109963820577482855049034029349121 : Int) * 1099511627776 ≤ (783119670675 : Int) * 12836075331237036648486210148221024200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2236382957810450265996142709137146495215104 rfl
  have hBridge19 : (rup (q11EdgeS003G013082E0LogArgument / pow2z q11EdgeS003G013082E0LogK)) = N3.frac (783119670675) 1099511627776 := root129_rup_cert (783119670675 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G013082E0LogUp = N3.frac (783119670675) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (783119670675 : Int) * 1099511627776 = (783119670675 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G013082E0LogArgument / pow2z q11EdgeS003G013082E0LogK)) = q11EdgeS003G013082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G013082E0LogY_exact : logCoordinate q11EdgeS003G013082E0LogDown = q11EdgeS003G013082E0LogY := by
  have hBridge1 : q11EdgeS003G013082E0LogDown = N3.frac (391559835337) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((391559835337 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-158195978551 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G013082E0LogDown - (1 : Rat)) = N3.frac (-158195978551) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((391559835337 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (941315649225 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G013082E0LogDown + (1 : Rat)) = N3.frac (941315649225) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (941315649225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (941315649225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-158195978551 : Int) * 549755813888 * (941315649225 : Int) = (-158195978551 : Int) * 549755813888 * (941315649225 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G013082E0LogDown - (1 : Rat)) / (q11EdgeS003G013082E0LogDown + (1 : Rat))) = N3.frac (-158195978551) (941315649225) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G013082E0LogDown = ((q11EdgeS003G013082E0LogDown - (1 : Rat)) / (q11EdgeS003G013082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G013082E0LogDown = N3.frac (-158195978551) (941315649225) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G013082E0LogY = N3.frac (-158195978551) (941315649225) := rfl
  have hInt23 : (941315649225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (941315649225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-158195978551 : Int) * 941315649225 = (-158195978551 : Int) * 941315649225 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G013082E0LogDown = q11EdgeS003G013082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G013082E0LogH0 : Rat := ((2021919338441646421033820945737814646703284692403537166847391381650432888101752764768556768971031100111243925541055053292 : Rat) / 2002738371147487570238409924413316949779768867497698763436270530822858154538318736880026771036888906215947818756103515625)
def q11EdgeS003G013082E0LogH1 : Rat := ((766442583877916793748155094539841583773155981271250499762779870922887926427019474684300121304467 : Rat) / 2260235339871165675573579220546881287142556780681861949444315856891559210401111177767486572265625)
def q11EdgeS003G013082E0LogH2 : Rat := ((520691312067096086009715495799490681674580442776080838735254548564119392 : Rat) / 2550839323398726013620022503260477963045222209946932428407212279541015625)
def q11EdgeS003G013082E0LogH3 : Rat := ((420501118800235558397574697189119062937837123067 : Rat) / 2878806971564367925414581861076634689434209765625)
def q11EdgeS003G013082E0LogH4 : Rat := ((369335569440818212690492 : Rat) / 3248942222078238558035625)
def q11EdgeS003G013082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G013082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G013082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G013082E0LogP1 : Rat := ((25025967629708452059601 : Rat) / 886075151475883243100625)
def q11EdgeS003G013082E0LogP2 : Rat := ((626299055803215278262047913632810898856279201 : Rat) / 785129174063009434203976871202718551663875390625)
def q11EdgeS003G013082E0LogP3 : Rat := ((15673739897048233003914187961064451515260946254957675524239948658801 : Rat) / 695683451836016185532733409980130353557787875440072480474694258056640625)
def q11EdgeS003G013082E0LogP4 : Rat := ((392250507299998965119320084579481225559241989936771591091999492846007050980279066065198401 : Rat) / 616427819964863366065521605603694896493424576549598713484813415515879784654848503027496337890625)
def q11EdgeS003G013082E0LogP5 : Rat := ((9816448498426492972585825911599590101095936456166746226246271618322422365118217785129954497276195783137141898001 : Rat) / 546201373949314791883202706658177349939936963863008753664437417497143133055905110058189119373696974422531223297119140625)
def q11EdgeS003G013082E0LogP6 : Rat := ((245666122360321553724606256442052538677508106139018756473960256123549250845361928541881745816798829076091150654066265132308398714757601 : Rat) / 483975465158474651785459566708651582936927888301439178133946758458767011537693644365956194574118980574161816709670029256944522917270660400390625)
theorem q11EdgeS003G013082E0LogH6_exact : hsum (q11EdgeS003G013082E0LogY ^ 2) 6 0 = q11EdgeS003G013082E0LogH6 := by
  have hBridge1 : q11EdgeS003G013082E0LogY = N3.frac (-158195978551) (941315649225) := rfl
  have hInt2 : (941315649225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (941315649225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (886075151475883243100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-158195978551 : Int) * (-158195978551 : Int) * (886075151475883243100625 : Int) = (25025967629708452059601 : Int) * 941315649225 * 941315649225 := rfl
  have hBridge6 : (q11EdgeS003G013082E0LogY * q11EdgeS003G013082E0LogY) = N3.frac (25025967629708452059601) (886075151475883243100625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082E0LogY ^ 2) = (q11EdgeS003G013082E0LogY * q11EdgeS003G013082E0LogY) := pow_two q11EdgeS003G013082E0LogY
  have hBridge8 : (q11EdgeS003G013082E0LogY ^ 2) = N3.frac (25025967629708452059601) (886075151475883243100625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G013082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G013082E0LogH5_exact : hsum (q11EdgeS003G013082E0LogY ^ 2) 5 1 = q11EdgeS003G013082E0LogH5 := by
  have hBridge1 : q11EdgeS003G013082E0LogY = N3.frac (-158195978551) (941315649225) := rfl
  have hInt2 : (941315649225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (941315649225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (886075151475883243100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-158195978551 : Int) * (-158195978551 : Int) * (886075151475883243100625 : Int) = (25025967629708452059601 : Int) * 941315649225 * 941315649225 := rfl
  have hBridge6 : (q11EdgeS003G013082E0LogY * q11EdgeS003G013082E0LogY) = N3.frac (25025967629708452059601) (886075151475883243100625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082E0LogY ^ 2) = (q11EdgeS003G013082E0LogY * q11EdgeS003G013082E0LogY) := pow_two q11EdgeS003G013082E0LogY
  have hBridge8 : (q11EdgeS003G013082E0LogY ^ 2) = N3.frac (25025967629708452059601) (886075151475883243100625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (886075151475883243100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (25025967629708452059601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 886075151475883243100625 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G013082E0LogY ^ 2) * q11EdgeS003G013082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G013082E0LogY ^ 2) * q11EdgeS003G013082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G013082E0LogY ^ 2) * q11EdgeS003G013082E0LogH6)) = q11EdgeS003G013082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082E0LogY ^ 2) 5 0 q11EdgeS003G013082E0LogH6 q11EdgeS003G013082E0LogH5 q11EdgeS003G013082E0LogH6_exact hBridge32
theorem q11EdgeS003G013082E0LogH4_exact : hsum (q11EdgeS003G013082E0LogY ^ 2) 4 2 = q11EdgeS003G013082E0LogH4 := by
  have hBridge1 : q11EdgeS003G013082E0LogY = N3.frac (-158195978551) (941315649225) := rfl
  have hInt2 : (941315649225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (941315649225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (886075151475883243100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-158195978551 : Int) * (-158195978551 : Int) * (886075151475883243100625 : Int) = (25025967629708452059601 : Int) * 941315649225 * 941315649225 := rfl
  have hBridge6 : (q11EdgeS003G013082E0LogY * q11EdgeS003G013082E0LogY) = N3.frac (25025967629708452059601) (886075151475883243100625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082E0LogY ^ 2) = (q11EdgeS003G013082E0LogY * q11EdgeS003G013082E0LogY) := pow_two q11EdgeS003G013082E0LogY
  have hBridge8 : (q11EdgeS003G013082E0LogY ^ 2) = N3.frac (25025967629708452059601) (886075151475883243100625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082E0LogH4 = N3.frac (369335569440818212690492) (3248942222078238558035625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (886075151475883243100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9746826666234715674106875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (25025967629708452059601 : Int) * (1 : Int) * (9746826666234715674106875 : Int) = (25025967629708452059601 : Int) * 886075151475883243100625 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G013082E0LogY ^ 2) * q11EdgeS003G013082E0LogH5) = N3.frac (25025967629708452059601) (9746826666234715674106875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9746826666234715674106875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3248942222078238558035625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9746826666234715674106875 + (25025967629708452059601 : Int) * 9) * (3248942222078238558035625 : Int) = (369335569440818212690492 : Int) * 9 * 9746826666234715674106875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G013082E0LogY ^ 2) * q11EdgeS003G013082E0LogH5)) = N3.frac (369335569440818212690492) (3248942222078238558035625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3248942222078238558035625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3248942222078238558035625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (369335569440818212690492 : Int) * 3248942222078238558035625 = (369335569440818212690492 : Int) * 3248942222078238558035625 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G013082E0LogY ^ 2) * q11EdgeS003G013082E0LogH5)) = q11EdgeS003G013082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082E0LogY ^ 2) 4 1 q11EdgeS003G013082E0LogH5 q11EdgeS003G013082E0LogH4 q11EdgeS003G013082E0LogH5_exact hBridge32
theorem q11EdgeS003G013082E0LogH3_exact : hsum (q11EdgeS003G013082E0LogY ^ 2) 3 3 = q11EdgeS003G013082E0LogH3 := by
  have hBridge1 : q11EdgeS003G013082E0LogY = N3.frac (-158195978551) (941315649225) := rfl
  have hInt2 : (941315649225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (941315649225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (886075151475883243100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-158195978551 : Int) * (-158195978551 : Int) * (886075151475883243100625 : Int) = (25025967629708452059601 : Int) * 941315649225 * 941315649225 := rfl
  have hBridge6 : (q11EdgeS003G013082E0LogY * q11EdgeS003G013082E0LogY) = N3.frac (25025967629708452059601) (886075151475883243100625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082E0LogY ^ 2) = (q11EdgeS003G013082E0LogY * q11EdgeS003G013082E0LogY) := pow_two q11EdgeS003G013082E0LogY
  have hBridge8 : (q11EdgeS003G013082E0LogY ^ 2) = N3.frac (25025967629708452059601) (886075151475883243100625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082E0LogH3 = N3.frac (420501118800235558397574697189119062937837123067) (2878806971564367925414581861076634689434209765625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082E0LogH4 = N3.frac (369335569440818212690492) (3248942222078238558035625) := rfl
  have hInt19 : (886075151475883243100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3248942222078238558035625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2878806971564367925414581861076634689434209765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (25025967629708452059601 : Int) * (369335569440818212690492 : Int) * (2878806971564367925414581861076634689434209765625 : Int) = (9242980005325854766920145606742678732950013692 : Int) * 886075151475883243100625 * 3248942222078238558035625 := rfl
  have hBridge23 : ((q11EdgeS003G013082E0LogY ^ 2) * q11EdgeS003G013082E0LogH4) = N3.frac (9242980005325854766920145606742678732950013692) (2878806971564367925414581861076634689434209765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2878806971564367925414581861076634689434209765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2878806971564367925414581861076634689434209765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2878806971564367925414581861076634689434209765625 + (9242980005325854766920145606742678732950013692 : Int) * 7) * (2878806971564367925414581861076634689434209765625 : Int) = (420501118800235558397574697189119062937837123067 : Int) * 7 * 2878806971564367925414581861076634689434209765625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G013082E0LogY ^ 2) * q11EdgeS003G013082E0LogH4)) = N3.frac (420501118800235558397574697189119062937837123067) (2878806971564367925414581861076634689434209765625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2878806971564367925414581861076634689434209765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2878806971564367925414581861076634689434209765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (420501118800235558397574697189119062937837123067 : Int) * 2878806971564367925414581861076634689434209765625 = (420501118800235558397574697189119062937837123067 : Int) * 2878806971564367925414581861076634689434209765625 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G013082E0LogY ^ 2) * q11EdgeS003G013082E0LogH4)) = q11EdgeS003G013082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082E0LogY ^ 2) 3 2 q11EdgeS003G013082E0LogH4 q11EdgeS003G013082E0LogH3 q11EdgeS003G013082E0LogH4_exact hBridge32
theorem q11EdgeS003G013082E0LogH2_exact : hsum (q11EdgeS003G013082E0LogY ^ 2) 2 4 = q11EdgeS003G013082E0LogH2 := by
  have hBridge1 : q11EdgeS003G013082E0LogY = N3.frac (-158195978551) (941315649225) := rfl
  have hInt2 : (941315649225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (941315649225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (886075151475883243100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-158195978551 : Int) * (-158195978551 : Int) * (886075151475883243100625 : Int) = (25025967629708452059601 : Int) * 941315649225 * 941315649225 := rfl
  have hBridge6 : (q11EdgeS003G013082E0LogY * q11EdgeS003G013082E0LogY) = N3.frac (25025967629708452059601) (886075151475883243100625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082E0LogY ^ 2) = (q11EdgeS003G013082E0LogY * q11EdgeS003G013082E0LogY) := pow_two q11EdgeS003G013082E0LogY
  have hBridge8 : (q11EdgeS003G013082E0LogY ^ 2) = N3.frac (25025967629708452059601) (886075151475883243100625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082E0LogH2 = N3.frac (520691312067096086009715495799490681674580442776080838735254548564119392) (2550839323398726013620022503260477963045222209946932428407212279541015625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082E0LogH3 = N3.frac (420501118800235558397574697189119062937837123067) (2878806971564367925414581861076634689434209765625) := rfl
  have hInt19 : (886075151475883243100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2878806971564367925414581861076634689434209765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2550839323398726013620022503260477963045222209946932428407212279541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (25025967629708452059601 : Int) * (420501118800235558397574697189119062937837123067 : Int) * (2550839323398726013620022503260477963045222209946932428407212279541015625 : Int) = (10523447387350883285710995147395089065536000786694353053812092655916267 : Int) * 886075151475883243100625 * 2878806971564367925414581861076634689434209765625 := rfl
  have hBridge23 : ((q11EdgeS003G013082E0LogY ^ 2) * q11EdgeS003G013082E0LogH3) = N3.frac (10523447387350883285710995147395089065536000786694353053812092655916267) (2550839323398726013620022503260477963045222209946932428407212279541015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2550839323398726013620022503260477963045222209946932428407212279541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2550839323398726013620022503260477963045222209946932428407212279541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2550839323398726013620022503260477963045222209946932428407212279541015625 + (10523447387350883285710995147395089065536000786694353053812092655916267 : Int) * 5) * (2550839323398726013620022503260477963045222209946932428407212279541015625 : Int) = (520691312067096086009715495799490681674580442776080838735254548564119392 : Int) * 5 * 2550839323398726013620022503260477963045222209946932428407212279541015625 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G013082E0LogY ^ 2) * q11EdgeS003G013082E0LogH3)) = N3.frac (520691312067096086009715495799490681674580442776080838735254548564119392) (2550839323398726013620022503260477963045222209946932428407212279541015625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2550839323398726013620022503260477963045222209946932428407212279541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2550839323398726013620022503260477963045222209946932428407212279541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (520691312067096086009715495799490681674580442776080838735254548564119392 : Int) * 2550839323398726013620022503260477963045222209946932428407212279541015625 = (520691312067096086009715495799490681674580442776080838735254548564119392 : Int) * 2550839323398726013620022503260477963045222209946932428407212279541015625 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G013082E0LogY ^ 2) * q11EdgeS003G013082E0LogH3)) = q11EdgeS003G013082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082E0LogY ^ 2) 2 3 q11EdgeS003G013082E0LogH3 q11EdgeS003G013082E0LogH2 q11EdgeS003G013082E0LogH3_exact hBridge32
theorem q11EdgeS003G013082E0LogH1_exact : hsum (q11EdgeS003G013082E0LogY ^ 2) 1 5 = q11EdgeS003G013082E0LogH1 := by
  have hBridge1 : q11EdgeS003G013082E0LogY = N3.frac (-158195978551) (941315649225) := rfl
  have hInt2 : (941315649225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (941315649225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (886075151475883243100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-158195978551 : Int) * (-158195978551 : Int) * (886075151475883243100625 : Int) = (25025967629708452059601 : Int) * 941315649225 * 941315649225 := rfl
  have hBridge6 : (q11EdgeS003G013082E0LogY * q11EdgeS003G013082E0LogY) = N3.frac (25025967629708452059601) (886075151475883243100625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082E0LogY ^ 2) = (q11EdgeS003G013082E0LogY * q11EdgeS003G013082E0LogY) := pow_two q11EdgeS003G013082E0LogY
  have hBridge8 : (q11EdgeS003G013082E0LogY ^ 2) = N3.frac (25025967629708452059601) (886075151475883243100625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082E0LogH1 = N3.frac (766442583877916793748155094539841583773155981271250499762779870922887926427019474684300121304467) (2260235339871165675573579220546881287142556780681861949444315856891559210401111177767486572265625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082E0LogH2 = N3.frac (520691312067096086009715495799490681674580442776080838735254548564119392) (2550839323398726013620022503260477963045222209946932428407212279541015625) := rfl
  have hInt19 : (886075151475883243100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2550839323398726013620022503260477963045222209946932428407212279541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2260235339871165675573579220546881287142556780681861949444315856891559210401111177767486572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (25025967629708452059601 : Int) * (520691312067096086009715495799490681674580442776080838735254548564119392 : Int) * (2260235339871165675573579220546881287142556780681861949444315856891559210401111177767486572265625 : Int) = (13030803920861568556962021024214488058970387710629849948007918625701522959982415428471263882592 : Int) * 886075151475883243100625 * 2550839323398726013620022503260477963045222209946932428407212279541015625 := rfl
  have hBridge23 : ((q11EdgeS003G013082E0LogY ^ 2) * q11EdgeS003G013082E0LogH2) = N3.frac (13030803920861568556962021024214488058970387710629849948007918625701522959982415428471263882592) (2260235339871165675573579220546881287142556780681861949444315856891559210401111177767486572265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2260235339871165675573579220546881287142556780681861949444315856891559210401111177767486572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2260235339871165675573579220546881287142556780681861949444315856891559210401111177767486572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2260235339871165675573579220546881287142556780681861949444315856891559210401111177767486572265625 + (13030803920861568556962021024214488058970387710629849948007918625701522959982415428471263882592 : Int) * 3) * (2260235339871165675573579220546881287142556780681861949444315856891559210401111177767486572265625 : Int) = (766442583877916793748155094539841583773155981271250499762779870922887926427019474684300121304467 : Int) * 3 * 2260235339871165675573579220546881287142556780681861949444315856891559210401111177767486572265625 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G013082E0LogY ^ 2) * q11EdgeS003G013082E0LogH2)) = N3.frac (766442583877916793748155094539841583773155981271250499762779870922887926427019474684300121304467) (2260235339871165675573579220546881287142556780681861949444315856891559210401111177767486572265625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2260235339871165675573579220546881287142556780681861949444315856891559210401111177767486572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2260235339871165675573579220546881287142556780681861949444315856891559210401111177767486572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (766442583877916793748155094539841583773155981271250499762779870922887926427019474684300121304467 : Int) * 2260235339871165675573579220546881287142556780681861949444315856891559210401111177767486572265625 = (766442583877916793748155094539841583773155981271250499762779870922887926427019474684300121304467 : Int) * 2260235339871165675573579220546881287142556780681861949444315856891559210401111177767486572265625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G013082E0LogY ^ 2) * q11EdgeS003G013082E0LogH2)) = q11EdgeS003G013082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082E0LogY ^ 2) 1 4 q11EdgeS003G013082E0LogH2 q11EdgeS003G013082E0LogH1 q11EdgeS003G013082E0LogH2_exact hBridge32
theorem q11EdgeS003G013082E0LogH0_exact : hsum (q11EdgeS003G013082E0LogY ^ 2) 0 6 = q11EdgeS003G013082E0LogH0 := by
  have hBridge1 : q11EdgeS003G013082E0LogY = N3.frac (-158195978551) (941315649225) := rfl
  have hInt2 : (941315649225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (941315649225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (886075151475883243100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-158195978551 : Int) * (-158195978551 : Int) * (886075151475883243100625 : Int) = (25025967629708452059601 : Int) * 941315649225 * 941315649225 := rfl
  have hBridge6 : (q11EdgeS003G013082E0LogY * q11EdgeS003G013082E0LogY) = N3.frac (25025967629708452059601) (886075151475883243100625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082E0LogY ^ 2) = (q11EdgeS003G013082E0LogY * q11EdgeS003G013082E0LogY) := pow_two q11EdgeS003G013082E0LogY
  have hBridge8 : (q11EdgeS003G013082E0LogY ^ 2) = N3.frac (25025967629708452059601) (886075151475883243100625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082E0LogH0 = N3.frac (2021919338441646421033820945737814646703284692403537166847391381650432888101752764768556768971031100111243925541055053292) (2002738371147487570238409924413316949779768867497698763436270530822858154538318736880026771036888906215947818756103515625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082E0LogH1 = N3.frac (766442583877916793748155094539841583773155981271250499762779870922887926427019474684300121304467) (2260235339871165675573579220546881287142556780681861949444315856891559210401111177767486572265625) := rfl
  have hInt19 : (886075151475883243100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2260235339871165675573579220546881287142556780681861949444315856891559210401111177767486572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2002738371147487570238409924413316949779768867497698763436270530822858154538318736880026771036888906215947818756103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (25025967629708452059601 : Int) * (766442583877916793748155094539841583773155981271250499762779870922887926427019474684300121304467 : Int) * (2002738371147487570238409924413316949779768867497698763436270530822858154538318736880026771036888906215947818756103515625 : Int) = (19180967294158850795411021324497696923515824905838403411120850827574733563434027888529997934142193895296106784951537667 : Int) * 886075151475883243100625 * 2260235339871165675573579220546881287142556780681861949444315856891559210401111177767486572265625 := rfl
  have hBridge23 : ((q11EdgeS003G013082E0LogY ^ 2) * q11EdgeS003G013082E0LogH1) = N3.frac (19180967294158850795411021324497696923515824905838403411120850827574733563434027888529997934142193895296106784951537667) (2002738371147487570238409924413316949779768867497698763436270530822858154538318736880026771036888906215947818756103515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2002738371147487570238409924413316949779768867497698763436270530822858154538318736880026771036888906215947818756103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2002738371147487570238409924413316949779768867497698763436270530822858154538318736880026771036888906215947818756103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2002738371147487570238409924413316949779768867497698763436270530822858154538318736880026771036888906215947818756103515625 + (19180967294158850795411021324497696923515824905838403411120850827574733563434027888529997934142193895296106784951537667 : Int) * 1) * (2002738371147487570238409924413316949779768867497698763436270530822858154538318736880026771036888906215947818756103515625 : Int) = (2021919338441646421033820945737814646703284692403537166847391381650432888101752764768556768971031100111243925541055053292 : Int) * 1 * 2002738371147487570238409924413316949779768867497698763436270530822858154538318736880026771036888906215947818756103515625 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G013082E0LogY ^ 2) * q11EdgeS003G013082E0LogH1)) = N3.frac (2021919338441646421033820945737814646703284692403537166847391381650432888101752764768556768971031100111243925541055053292) (2002738371147487570238409924413316949779768867497698763436270530822858154538318736880026771036888906215947818756103515625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2002738371147487570238409924413316949779768867497698763436270530822858154538318736880026771036888906215947818756103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2002738371147487570238409924413316949779768867497698763436270530822858154538318736880026771036888906215947818756103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2021919338441646421033820945737814646703284692403537166847391381650432888101752764768556768971031100111243925541055053292 : Int) * 2002738371147487570238409924413316949779768867497698763436270530822858154538318736880026771036888906215947818756103515625 = (2021919338441646421033820945737814646703284692403537166847391381650432888101752764768556768971031100111243925541055053292 : Int) * 2002738371147487570238409924413316949779768867497698763436270530822858154538318736880026771036888906215947818756103515625 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G013082E0LogY ^ 2) * q11EdgeS003G013082E0LogH1)) = q11EdgeS003G013082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082E0LogY ^ 2) 0 5 q11EdgeS003G013082E0LogH1 q11EdgeS003G013082E0LogH0 q11EdgeS003G013082E0LogH1_exact hBridge32
theorem q11EdgeS003G013082E0LogP0_exact : (q11EdgeS003G013082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G013082E0LogP0 := by
  have hBridge1 : q11EdgeS003G013082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G013082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G013082E0LogP1_exact : (q11EdgeS003G013082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G013082E0LogP1 := by
  have hBridge1 : q11EdgeS003G013082E0LogP1 = N3.frac (25025967629708452059601) (886075151475883243100625) := rfl
  have hBridge2 : q11EdgeS003G013082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G013082E0LogY = N3.frac (-158195978551) (941315649225) := rfl
  have hInt4 : (941315649225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (941315649225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (886075151475883243100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-158195978551 : Int) * (-158195978551 : Int) * (886075151475883243100625 : Int) = (25025967629708452059601 : Int) * 941315649225 * 941315649225 := rfl
  have hBridge8 : (q11EdgeS003G013082E0LogY * q11EdgeS003G013082E0LogY) = N3.frac (25025967629708452059601) (886075151475883243100625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082E0LogY ^ 2) = (q11EdgeS003G013082E0LogY * q11EdgeS003G013082E0LogY) := pow_two q11EdgeS003G013082E0LogY
  have hBridge10 : (q11EdgeS003G013082E0LogY ^ 2) = N3.frac (25025967629708452059601) (886075151475883243100625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (886075151475883243100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (886075151475883243100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (25025967629708452059601 : Int) * (886075151475883243100625 : Int) = (25025967629708452059601 : Int) * 1 * 886075151475883243100625 := rfl
  have hBridge15 : (q11EdgeS003G013082E0LogP0 * (q11EdgeS003G013082E0LogY ^ 2)) = N3.frac (25025967629708452059601) (886075151475883243100625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (886075151475883243100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (886075151475883243100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25025967629708452059601 : Int) * 886075151475883243100625 = (25025967629708452059601 : Int) * 886075151475883243100625 := rfl
  have hBridge19 : (q11EdgeS003G013082E0LogP0 * (q11EdgeS003G013082E0LogY ^ 2)) = q11EdgeS003G013082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082E0LogY ^ 2) 0 q11EdgeS003G013082E0LogP0 q11EdgeS003G013082E0LogP1 q11EdgeS003G013082E0LogP0_exact hBridge19
theorem q11EdgeS003G013082E0LogP2_exact : (q11EdgeS003G013082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G013082E0LogP2 := by
  have hBridge1 : q11EdgeS003G013082E0LogP2 = N3.frac (626299055803215278262047913632810898856279201) (785129174063009434203976871202718551663875390625) := rfl
  have hBridge2 : q11EdgeS003G013082E0LogP1 = N3.frac (25025967629708452059601) (886075151475883243100625) := rfl
  have hBridge3 : q11EdgeS003G013082E0LogY = N3.frac (-158195978551) (941315649225) := rfl
  have hInt4 : (941315649225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (941315649225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (886075151475883243100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-158195978551 : Int) * (-158195978551 : Int) * (886075151475883243100625 : Int) = (25025967629708452059601 : Int) * 941315649225 * 941315649225 := rfl
  have hBridge8 : (q11EdgeS003G013082E0LogY * q11EdgeS003G013082E0LogY) = N3.frac (25025967629708452059601) (886075151475883243100625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082E0LogY ^ 2) = (q11EdgeS003G013082E0LogY * q11EdgeS003G013082E0LogY) := pow_two q11EdgeS003G013082E0LogY
  have hBridge10 : (q11EdgeS003G013082E0LogY ^ 2) = N3.frac (25025967629708452059601) (886075151475883243100625) := hBridge9.trans hBridge8
  have hInt11 : (886075151475883243100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (886075151475883243100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (785129174063009434203976871202718551663875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25025967629708452059601 : Int) * (25025967629708452059601 : Int) * (785129174063009434203976871202718551663875390625 : Int) = (626299055803215278262047913632810898856279201 : Int) * 886075151475883243100625 * 886075151475883243100625 := rfl
  have hBridge15 : (q11EdgeS003G013082E0LogP1 * (q11EdgeS003G013082E0LogY ^ 2)) = N3.frac (626299055803215278262047913632810898856279201) (785129174063009434203976871202718551663875390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (785129174063009434203976871202718551663875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (785129174063009434203976871202718551663875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (626299055803215278262047913632810898856279201 : Int) * 785129174063009434203976871202718551663875390625 = (626299055803215278262047913632810898856279201 : Int) * 785129174063009434203976871202718551663875390625 := rfl
  have hBridge19 : (q11EdgeS003G013082E0LogP1 * (q11EdgeS003G013082E0LogY ^ 2)) = q11EdgeS003G013082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082E0LogY ^ 2) 1 q11EdgeS003G013082E0LogP1 q11EdgeS003G013082E0LogP2 q11EdgeS003G013082E0LogP1_exact hBridge19
theorem q11EdgeS003G013082E0LogP3_exact : (q11EdgeS003G013082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G013082E0LogP3 := by
  have hBridge1 : q11EdgeS003G013082E0LogP3 = N3.frac (15673739897048233003914187961064451515260946254957675524239948658801) (695683451836016185532733409980130353557787875440072480474694258056640625) := rfl
  have hBridge2 : q11EdgeS003G013082E0LogP2 = N3.frac (626299055803215278262047913632810898856279201) (785129174063009434203976871202718551663875390625) := rfl
  have hBridge3 : q11EdgeS003G013082E0LogY = N3.frac (-158195978551) (941315649225) := rfl
  have hInt4 : (941315649225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (941315649225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (886075151475883243100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-158195978551 : Int) * (-158195978551 : Int) * (886075151475883243100625 : Int) = (25025967629708452059601 : Int) * 941315649225 * 941315649225 := rfl
  have hBridge8 : (q11EdgeS003G013082E0LogY * q11EdgeS003G013082E0LogY) = N3.frac (25025967629708452059601) (886075151475883243100625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082E0LogY ^ 2) = (q11EdgeS003G013082E0LogY * q11EdgeS003G013082E0LogY) := pow_two q11EdgeS003G013082E0LogY
  have hBridge10 : (q11EdgeS003G013082E0LogY ^ 2) = N3.frac (25025967629708452059601) (886075151475883243100625) := hBridge9.trans hBridge8
  have hInt11 : (785129174063009434203976871202718551663875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (886075151475883243100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (695683451836016185532733409980130353557787875440072480474694258056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (626299055803215278262047913632810898856279201 : Int) * (25025967629708452059601 : Int) * (695683451836016185532733409980130353557787875440072480474694258056640625 : Int) = (15673739897048233003914187961064451515260946254957675524239948658801 : Int) * 785129174063009434203976871202718551663875390625 * 886075151475883243100625 := rfl
  have hBridge15 : (q11EdgeS003G013082E0LogP2 * (q11EdgeS003G013082E0LogY ^ 2)) = N3.frac (15673739897048233003914187961064451515260946254957675524239948658801) (695683451836016185532733409980130353557787875440072480474694258056640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (695683451836016185532733409980130353557787875440072480474694258056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (695683451836016185532733409980130353557787875440072480474694258056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15673739897048233003914187961064451515260946254957675524239948658801 : Int) * 695683451836016185532733409980130353557787875440072480474694258056640625 = (15673739897048233003914187961064451515260946254957675524239948658801 : Int) * 695683451836016185532733409980130353557787875440072480474694258056640625 := rfl
  have hBridge19 : (q11EdgeS003G013082E0LogP2 * (q11EdgeS003G013082E0LogY ^ 2)) = q11EdgeS003G013082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082E0LogY ^ 2) 2 q11EdgeS003G013082E0LogP2 q11EdgeS003G013082E0LogP3 q11EdgeS003G013082E0LogP2_exact hBridge19
theorem q11EdgeS003G013082E0LogP4_exact : (q11EdgeS003G013082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G013082E0LogP4 := by
  have hBridge1 : q11EdgeS003G013082E0LogP4 = N3.frac (392250507299998965119320084579481225559241989936771591091999492846007050980279066065198401) (616427819964863366065521605603694896493424576549598713484813415515879784654848503027496337890625) := rfl
  have hBridge2 : q11EdgeS003G013082E0LogP3 = N3.frac (15673739897048233003914187961064451515260946254957675524239948658801) (695683451836016185532733409980130353557787875440072480474694258056640625) := rfl
  have hBridge3 : q11EdgeS003G013082E0LogY = N3.frac (-158195978551) (941315649225) := rfl
  have hInt4 : (941315649225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (941315649225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (886075151475883243100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-158195978551 : Int) * (-158195978551 : Int) * (886075151475883243100625 : Int) = (25025967629708452059601 : Int) * 941315649225 * 941315649225 := rfl
  have hBridge8 : (q11EdgeS003G013082E0LogY * q11EdgeS003G013082E0LogY) = N3.frac (25025967629708452059601) (886075151475883243100625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082E0LogY ^ 2) = (q11EdgeS003G013082E0LogY * q11EdgeS003G013082E0LogY) := pow_two q11EdgeS003G013082E0LogY
  have hBridge10 : (q11EdgeS003G013082E0LogY ^ 2) = N3.frac (25025967629708452059601) (886075151475883243100625) := hBridge9.trans hBridge8
  have hInt11 : (695683451836016185532733409980130353557787875440072480474694258056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (886075151475883243100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (616427819964863366065521605603694896493424576549598713484813415515879784654848503027496337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15673739897048233003914187961064451515260946254957675524239948658801 : Int) * (25025967629708452059601 : Int) * (616427819964863366065521605603694896493424576549598713484813415515879784654848503027496337890625 : Int) = (392250507299998965119320084579481225559241989936771591091999492846007050980279066065198401 : Int) * 695683451836016185532733409980130353557787875440072480474694258056640625 * 886075151475883243100625 := rfl
  have hBridge15 : (q11EdgeS003G013082E0LogP3 * (q11EdgeS003G013082E0LogY ^ 2)) = N3.frac (392250507299998965119320084579481225559241989936771591091999492846007050980279066065198401) (616427819964863366065521605603694896493424576549598713484813415515879784654848503027496337890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (616427819964863366065521605603694896493424576549598713484813415515879784654848503027496337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (616427819964863366065521605603694896493424576549598713484813415515879784654848503027496337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (392250507299998965119320084579481225559241989936771591091999492846007050980279066065198401 : Int) * 616427819964863366065521605603694896493424576549598713484813415515879784654848503027496337890625 = (392250507299998965119320084579481225559241989936771591091999492846007050980279066065198401 : Int) * 616427819964863366065521605603694896493424576549598713484813415515879784654848503027496337890625 := rfl
  have hBridge19 : (q11EdgeS003G013082E0LogP3 * (q11EdgeS003G013082E0LogY ^ 2)) = q11EdgeS003G013082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082E0LogY ^ 2) 3 q11EdgeS003G013082E0LogP3 q11EdgeS003G013082E0LogP4 q11EdgeS003G013082E0LogP3_exact hBridge19
theorem q11EdgeS003G013082E0LogP5_exact : (q11EdgeS003G013082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G013082E0LogP5 := by
  have hBridge1 : q11EdgeS003G013082E0LogP5 = N3.frac (9816448498426492972585825911599590101095936456166746226246271618322422365118217785129954497276195783137141898001) (546201373949314791883202706658177349939936963863008753664437417497143133055905110058189119373696974422531223297119140625) := rfl
  have hBridge2 : q11EdgeS003G013082E0LogP4 = N3.frac (392250507299998965119320084579481225559241989936771591091999492846007050980279066065198401) (616427819964863366065521605603694896493424576549598713484813415515879784654848503027496337890625) := rfl
  have hBridge3 : q11EdgeS003G013082E0LogY = N3.frac (-158195978551) (941315649225) := rfl
  have hInt4 : (941315649225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (941315649225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (886075151475883243100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-158195978551 : Int) * (-158195978551 : Int) * (886075151475883243100625 : Int) = (25025967629708452059601 : Int) * 941315649225 * 941315649225 := rfl
  have hBridge8 : (q11EdgeS003G013082E0LogY * q11EdgeS003G013082E0LogY) = N3.frac (25025967629708452059601) (886075151475883243100625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082E0LogY ^ 2) = (q11EdgeS003G013082E0LogY * q11EdgeS003G013082E0LogY) := pow_two q11EdgeS003G013082E0LogY
  have hBridge10 : (q11EdgeS003G013082E0LogY ^ 2) = N3.frac (25025967629708452059601) (886075151475883243100625) := hBridge9.trans hBridge8
  have hInt11 : (616427819964863366065521605603694896493424576549598713484813415515879784654848503027496337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (886075151475883243100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (546201373949314791883202706658177349939936963863008753664437417497143133055905110058189119373696974422531223297119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (392250507299998965119320084579481225559241989936771591091999492846007050980279066065198401 : Int) * (25025967629708452059601 : Int) * (546201373949314791883202706658177349939936963863008753664437417497143133055905110058189119373696974422531223297119140625 : Int) = (9816448498426492972585825911599590101095936456166746226246271618322422365118217785129954497276195783137141898001 : Int) * 616427819964863366065521605603694896493424576549598713484813415515879784654848503027496337890625 * 886075151475883243100625 := rfl
  have hBridge15 : (q11EdgeS003G013082E0LogP4 * (q11EdgeS003G013082E0LogY ^ 2)) = N3.frac (9816448498426492972585825911599590101095936456166746226246271618322422365118217785129954497276195783137141898001) (546201373949314791883202706658177349939936963863008753664437417497143133055905110058189119373696974422531223297119140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (546201373949314791883202706658177349939936963863008753664437417497143133055905110058189119373696974422531223297119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (546201373949314791883202706658177349939936963863008753664437417497143133055905110058189119373696974422531223297119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9816448498426492972585825911599590101095936456166746226246271618322422365118217785129954497276195783137141898001 : Int) * 546201373949314791883202706658177349939936963863008753664437417497143133055905110058189119373696974422531223297119140625 = (9816448498426492972585825911599590101095936456166746226246271618322422365118217785129954497276195783137141898001 : Int) * 546201373949314791883202706658177349939936963863008753664437417497143133055905110058189119373696974422531223297119140625 := rfl
  have hBridge19 : (q11EdgeS003G013082E0LogP4 * (q11EdgeS003G013082E0LogY ^ 2)) = q11EdgeS003G013082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082E0LogY ^ 2) 4 q11EdgeS003G013082E0LogP4 q11EdgeS003G013082E0LogP5 q11EdgeS003G013082E0LogP4_exact hBridge19
theorem q11EdgeS003G013082E0LogP6_exact : (q11EdgeS003G013082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G013082E0LogP6 := by
  have hBridge1 : q11EdgeS003G013082E0LogP6 = N3.frac (245666122360321553724606256442052538677508106139018756473960256123549250845361928541881745816798829076091150654066265132308398714757601) (483975465158474651785459566708651582936927888301439178133946758458767011537693644365956194574118980574161816709670029256944522917270660400390625) := rfl
  have hBridge2 : q11EdgeS003G013082E0LogP5 = N3.frac (9816448498426492972585825911599590101095936456166746226246271618322422365118217785129954497276195783137141898001) (546201373949314791883202706658177349939936963863008753664437417497143133055905110058189119373696974422531223297119140625) := rfl
  have hBridge3 : q11EdgeS003G013082E0LogY = N3.frac (-158195978551) (941315649225) := rfl
  have hInt4 : (941315649225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (941315649225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (886075151475883243100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-158195978551 : Int) * (-158195978551 : Int) * (886075151475883243100625 : Int) = (25025967629708452059601 : Int) * 941315649225 * 941315649225 := rfl
  have hBridge8 : (q11EdgeS003G013082E0LogY * q11EdgeS003G013082E0LogY) = N3.frac (25025967629708452059601) (886075151475883243100625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082E0LogY ^ 2) = (q11EdgeS003G013082E0LogY * q11EdgeS003G013082E0LogY) := pow_two q11EdgeS003G013082E0LogY
  have hBridge10 : (q11EdgeS003G013082E0LogY ^ 2) = N3.frac (25025967629708452059601) (886075151475883243100625) := hBridge9.trans hBridge8
  have hInt11 : (546201373949314791883202706658177349939936963863008753664437417497143133055905110058189119373696974422531223297119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (886075151475883243100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (483975465158474651785459566708651582936927888301439178133946758458767011537693644365956194574118980574161816709670029256944522917270660400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9816448498426492972585825911599590101095936456166746226246271618322422365118217785129954497276195783137141898001 : Int) * (25025967629708452059601 : Int) * (483975465158474651785459566708651582936927888301439178133946758458767011537693644365956194574118980574161816709670029256944522917270660400390625 : Int) = (245666122360321553724606256442052538677508106139018756473960256123549250845361928541881745816798829076091150654066265132308398714757601 : Int) * 546201373949314791883202706658177349939936963863008753664437417497143133055905110058189119373696974422531223297119140625 * 886075151475883243100625 := rfl
  have hBridge15 : (q11EdgeS003G013082E0LogP5 * (q11EdgeS003G013082E0LogY ^ 2)) = N3.frac (245666122360321553724606256442052538677508106139018756473960256123549250845361928541881745816798829076091150654066265132308398714757601) (483975465158474651785459566708651582936927888301439178133946758458767011537693644365956194574118980574161816709670029256944522917270660400390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (483975465158474651785459566708651582936927888301439178133946758458767011537693644365956194574118980574161816709670029256944522917270660400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (483975465158474651785459566708651582936927888301439178133946758458767011537693644365956194574118980574161816709670029256944522917270660400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (245666122360321553724606256442052538677508106139018756473960256123549250845361928541881745816798829076091150654066265132308398714757601 : Int) * 483975465158474651785459566708651582936927888301439178133946758458767011537693644365956194574118980574161816709670029256944522917270660400390625 = (245666122360321553724606256442052538677508106139018756473960256123549250845361928541881745816798829076091150654066265132308398714757601 : Int) * 483975465158474651785459566708651582936927888301439178133946758458767011537693644365956194574118980574161816709670029256944522917270660400390625 := rfl
  have hBridge19 : (q11EdgeS003G013082E0LogP5 * (q11EdgeS003G013082E0LogY ^ 2)) = q11EdgeS003G013082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082E0LogY ^ 2) 5 q11EdgeS003G013082E0LogP5 q11EdgeS003G013082E0LogP6 q11EdgeS003G013082E0LogP5_exact hBridge19
def q11EdgeS003G013082E0LogPositive : QI := ⟨((956633212429 : Rat) / 549755813888), ((956633212623 : Rat) / 549755813888)⟩
theorem q11EdgeS003G013082E0LogPositive_exact : logPos q11EdgeS003G013082E0LogArgument q11EdgeS003G013082E0LogK = q11EdgeS003G013082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G013082E0LogArgument q11EdgeS003G013082E0LogK q11EdgeS003G013082E0LogDown q11EdgeS003G013082E0LogUp q11EdgeS003G013082E0LogY q11EdgeS003G013082E0LogH0 q11EdgeS003G013082E0LogP6 q11EdgeS003G013082E0LogPositive
    q11EdgeS003G013082E0LogDown_exact q11EdgeS003G013082E0LogUp_exact q11EdgeS003G013082E0LogY_exact q11EdgeS003G013082E0LogH0_exact q11EdgeS003G013082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082E0LogDown = N3.frac (391559835337) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G013082E0LogUp = N3.frac (783119670675) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G013082E0LogY = N3.frac (-158195978551) (941315649225) := rfl
  have hBridge7 : q11EdgeS003G013082E0LogH0 = N3.frac (2021919338441646421033820945737814646703284692403537166847391381650432888101752764768556768971031100111243925541055053292) (2002738371147487570238409924413316949779768867497698763436270530822858154538318736880026771036888906215947818756103515625) := rfl
  have hBridge8 : q11EdgeS003G013082E0LogP6 = N3.frac (245666122360321553724606256442052538677508106139018756473960256123549250845361928541881745816798829076091150654066265132308398714757601) (483975465158474651785459566708651582936927888301439178133946758458767011537693644365956194574118980574161816709670029256944522917270660400390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (391559835337 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 391559835336 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G013082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (941315649225 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 941315649224 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-158195978551 : Int) * 1 < (0 : Int) * 941315649225 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 158195978550 rfl
  have hBridge16 : q11EdgeS003G013082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G013082E0LogY) = N3.frac (158195978551) (941315649225) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-158195978551) (941315649225))
  have hInt18 : (941315649225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2002738371147487570238409924413316949779768867497698763436270530822858154538318736880026771036888906215947818756103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1885208970064516270406586626030804621817639852279039312697492686634254097209322881946204350913969507178865059061124212741851806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-158195978551 : Int) * (2021919338441646421033820945737814646703284692403537166847391381650432888101752764768556768971031100111243925541055053292 : Int) * (1885208970064516270406586626030804621817639852279039312697492686634254097209322881946204350913969507178865059061124212741851806640625 : Int) = (-319859508295966806986992253577513860719486468060716598283121235301874136146009863480831555103367098253552277758821786280491393939892 : Int) * 941315649225 * 2002738371147487570238409924413316949779768867497698763436270530822858154538318736880026771036888906215947818756103515625 := rfl
  have hBridge22 : (q11EdgeS003G013082E0LogY * q11EdgeS003G013082E0LogH0) = N3.frac (-319859508295966806986992253577513860719486468060716598283121235301874136146009863480831555103367098253552277758821786280491393939892) (1885208970064516270406586626030804621817639852279039312697492686634254097209322881946204350913969507178865059061124212741851806640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1885208970064516270406586626030804621817639852279039312697492686634254097209322881946204350913969507178865059061124212741851806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1885208970064516270406586626030804621817639852279039312697492686634254097209322881946204350913969507178865059061124212741851806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-319859508295966806986992253577513860719486468060716598283121235301874136146009863480831555103367098253552277758821786280491393939892 : Int) * (1885208970064516270406586626030804621817639852279039312697492686634254097209322881946204350913969507178865059061124212741851806640625 : Int) = (-639719016591933613973984507155027721438972936121433196566242470603748272292019726961663110206734196507104555517643572560982787879784 : Int) * 1 * 1885208970064516270406586626030804621817639852279039312697492686634254097209322881946204350913969507178865059061124212741851806640625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G013082E0LogY * q11EdgeS003G013082E0LogH0)) = N3.frac (-639719016591933613973984507155027721438972936121433196566242470603748272292019726961663110206734196507104555517643572560982787879784) (1885208970064516270406586626030804621817639852279039312697492686634254097209322881946204350913969507178865059061124212741851806640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (941315649225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (483975465158474651785459566708651582936927888301439178133946758458767011537693644365956194574118980574161816709670029256944522917270660400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (455573679194620934356135677451341561216598207403477502467006516950198529858617158405496318783447230581562293756268496925525477929678522659838199615478515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (158195978551 : Int) * (245666122360321553724606256442052538677508106139018756473960256123549250845361928541881745816798829076091150654066265132308398714757601 : Int) * (455573679194620934356135677451341561216598207403477502467006516950198529858617158405496318783447230581562293756268496925525477929678522659838199615478515625 : Int) = (38863392623620770006480805505027348983042170264896842623341309067747463692724994265443519366412741540003230815791576499803338620196949414960216151 : Int) * 941315649225 * 483975465158474651785459566708651582936927888301439178133946758458767011537693644365956194574118980574161816709670029256944522917270660400390625 := rfl
  have hBridge32 : ((-q11EdgeS003G013082E0LogY) * q11EdgeS003G013082E0LogP6) = N3.frac (38863392623620770006480805505027348983042170264896842623341309067747463692724994265443519366412741540003230815791576499803338620196949414960216151) (455573679194620934356135677451341561216598207403477502467006516950198529858617158405496318783447230581562293756268496925525477929678522659838199615478515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (941315649225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (941315649225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (886075151475883243100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-158195978551 : Int) * (-158195978551 : Int) * (886075151475883243100625 : Int) = (25025967629708452059601 : Int) * 941315649225 * 941315649225 := rfl
  have hBridge37 : (q11EdgeS003G013082E0LogY * q11EdgeS003G013082E0LogY) = N3.frac (25025967629708452059601) (886075151475883243100625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G013082E0LogY ^ 2) = (q11EdgeS003G013082E0LogY * q11EdgeS003G013082E0LogY) := pow_two q11EdgeS003G013082E0LogY
  have hBridge39 : (q11EdgeS003G013082E0LogY ^ 2) = N3.frac (25025967629708452059601) (886075151475883243100625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (886075151475883243100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (886075151475883243100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 886075151475883243100625 - (25025967629708452059601 : Int) * 1) * (886075151475883243100625 : Int) = (861049183846174791041024 : Int) * 1 * 886075151475883243100625 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G013082E0LogY ^ 2)) = N3.frac (861049183846174791041024) (886075151475883243100625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (455573679194620934356135677451341561216598207403477502467006516950198529858617158405496318783447230581562293756268496925525477929678522659838199615478515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (886075151475883243100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (442706630469147135882764895430328315790238319991210179766543116012012547086552847710852950710485767971860260358501339038266786856304640000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (861049183846174791041024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (38863392623620770006480805505027348983042170264896842623341309067747463692724994265443519366412741540003230815791576499803338620196949414960216151 : Int) * 886075151475883243100625 * (442706630469147135882764895430328315790238319991210179766543116012012547086552847710852950710485767971860260358501339038266786856304640000000000000000000000 : Int) = (38863392623620770006480805505027348983042170264896842623341309067747463692724994265443519366412741540003230815791576499803338620196949414960216151 : Int) * 455573679194620934356135677451341561216598207403477502467006516950198529858617158405496318783447230581562293756268496925525477929678522659838199615478515625 * (861049183846174791041024 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G013082E0LogY) * q11EdgeS003G013082E0LogP6) / ((1 : Rat) - (q11EdgeS003G013082E0LogY ^ 2))) = N3.frac (38863392623620770006480805505027348983042170264896842623341309067747463692724994265443519366412741540003230815791576499803338620196949414960216151) (442706630469147135882764895430328315790238319991210179766543116012012547086552847710852950710485767971860260358501339038266786856304640000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (442706630469147135882764895430328315790238319991210179766543116012012547086552847710852950710485767971860260358501339038266786856304640000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (221353315234573567941382447715164157895119159995605089883271558006006273543276423855426475355242883985930130179250669519133393428152320000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (38863392623620770006480805505027348983042170264896842623341309067747463692724994265443519366412741540003230815791576499803338620196949414960216151 : Int) * (221353315234573567941382447715164157895119159995605089883271558006006273543276423855426475355242883985930130179250669519133393428152320000000000000000000000 : Int) = (38863392623620770006480805505027348983042170264896842623341309067747463692724994265443519366412741540003230815791576499803338620196949414960216151 : Int) * 1 * 442706630469147135882764895430328315790238319991210179766543116012012547086552847710852950710485767971860260358501339038266786856304640000000000000000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G013082E0LogY) * q11EdgeS003G013082E0LogP6) / ((1 : Rat) - (q11EdgeS003G013082E0LogY ^ 2)))) = N3.frac (38863392623620770006480805505027348983042170264896842623341309067747463692724994265443519366412741540003230815791576499803338620196949414960216151) (221353315234573567941382447715164157895119159995605089883271558006006273543276423855426475355242883985930130179250669519133393428152320000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS003G013082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G013082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G013082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G013082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((783119670675 : Int) * 549755813888 - (391559835337 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G013082E0LogUp - q11EdgeS003G013082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (783119670674 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (391559835337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (783119670674 : Int) = (1 : Int) * 1099511627776 * (391559835337 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G013082E0LogUp - q11EdgeS003G013082E0LogDown) / q11EdgeS003G013082E0LogDown) = N3.frac (1) (783119670674) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1885208970064516270406586626030804621817639852279039312697492686634254097209322881946204350913969507178865059061124212741851806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (221353315234573567941382447715164157895119159995605089883271558006006273543276423855426475355242883985930130179250669519133393428152320000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (44270663046914713588276489543032831579023831999121017976654311601201254708655284771085295071048576797186026035850133903826678685630464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-639719016591933613973984507155027721438972936121433196566242470603748272292019726961663110206734196507104555517643572560982787879784 : Int) * 221353315234573567941382447715164157895119159995605089883271558006006273543276423855426475355242883985930130179250669519133393428152320000000000000000000000 - (38863392623620770006480805505027348983042170264896842623341309067747463692724994265443519366412741540003230815791576499803338620196949414960216151 : Int) * 1885208970064516270406586626030804621817639852279039312697492686634254097209322881946204350913969507178865059061124212741851806640625) * (44270663046914713588276489543032831579023831999121017976654311601201254708655284771085295071048576797186026035850133903826678685630464000000000000000000000 : Int) = (-15022623747609823649056486751318145962265239566131022509723841146930264966342828899206330105368274934311794876522055195793756698800369650202680352495432107 : Int) * 1885208970064516270406586626030804621817639852279039312697492686634254097209322881946204350913969507178865059061124212741851806640625 * 221353315234573567941382447715164157895119159995605089883271558006006273543276423855426475355242883985930130179250669519133393428152320000000000000000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G013082E0LogY * q11EdgeS003G013082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G013082E0LogY) * q11EdgeS003G013082E0LogP6) / ((1 : Rat) - (q11EdgeS003G013082E0LogY ^ 2))))) = N3.frac (-15022623747609823649056486751318145962265239566131022509723841146930264966342828899206330105368274934311794876522055195793756698800369650202680352495432107) (44270663046914713588276489543032831579023831999121017976654311601201254708655284771085295071048576797186026035850133903826678685630464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G013082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (44270663046914713588276489543032831579023831999121017976654311601201254708655284771085295071048576797186026035850133903826678685630464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (44270663046914713588276489543032831579023831999121017976654311601201254708655284771085295071048576797186026035850133903826678685630464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-15022623747609823649056486751318145962265239566131022509723841146930264966342828899206330105368274934311794876522055195793756698800369650202680352495432107 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 44270663046914713588276489543032831579023831999121017976654311601201254708655284771085295071048576797186026035850133903826678685630464000000000000000000000) * (44270663046914713588276489543032831579023831999121017976654311601201254708655284771085295071048576797186026035850133903826678685630464000000000000000000000 : Int) = (77035632069855050977309324472032181449740960788140910644712416865608691350900875624497658205940197706008103769959691069043967410589553431766246756108406357 : Int) * 44270663046914713588276489543032831579023831999121017976654311601201254708655284771085295071048576797186026035850133903826678685630464000000000000000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G013082E0LogY * q11EdgeS003G013082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G013082E0LogY) * q11EdgeS003G013082E0LogP6) / ((1 : Rat) - (q11EdgeS003G013082E0LogY ^ 2))))) + ((q11EdgeS003G013082E0LogK : Rat) * L2.lo)) = N3.frac (77035632069855050977309324472032181449740960788140910644712416865608691350900875624497658205940197706008103769959691069043967410589553431766246756108406357) (44270663046914713588276489543032831579023831999121017976654311601201254708655284771085295071048576797186026035850133903826678685630464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1885208970064516270406586626030804621817639852279039312697492686634254097209322881946204350913969507178865059061124212741851806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (221353315234573567941382447715164157895119159995605089883271558006006273543276423855426475355242883985930130179250669519133393428152320000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (221353315234573567941382447715164157895119159995605089883271558006006273543276423855426475355242883985930130179250669519133393428152320000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-639719016591933613973984507155027721438972936121433196566242470603748272292019726961663110206734196507104555517643572560982787879784 : Int) * 221353315234573567941382447715164157895119159995605089883271558006006273543276423855426475355242883985930130179250669519133393428152320000000000000000000000 + (38863392623620770006480805505027348983042170264896842623341309067747463692724994265443519366412741540003230815791576499803338620196949414960216151 : Int) * 1885208970064516270406586626030804621817639852279039312697492686634254097209322881946204350913969507178865059061124212741851806640625) * (221353315234573567941382447715164157895119159995605089883271558006006273543276423855426475355242883985930130179250669519133393428152320000000000000000000000 : Int) = (-75113118660322332998040893743629118801271499864570772018825520487968706696219217110581661995954335938733491302603814347385630494395171010619502932556728233 : Int) * 1885208970064516270406586626030804621817639852279039312697492686634254097209322881946204350913969507178865059061124212741851806640625 * 221353315234573567941382447715164157895119159995605089883271558006006273543276423855426475355242883985930130179250669519133393428152320000000000000000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G013082E0LogY * q11EdgeS003G013082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G013082E0LogY) * q11EdgeS003G013082E0LogP6) / ((1 : Rat) - (q11EdgeS003G013082E0LogY ^ 2))))) = N3.frac (-75113118660322332998040893743629118801271499864570772018825520487968706696219217110581661995954335938733491302603814347385630494395171010619502932556728233) (221353315234573567941382447715164157895119159995605089883271558006006273543276423855426475355242883985930130179250669519133393428152320000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (221353315234573567941382447715164157895119159995605089883271558006006273543276423855426475355242883985930130179250669519133393428152320000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (783119670674 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (221353315234573567941382447715164157895119159995605089883271558006006273543276423855426475355242883985930130179250669519133393428152320000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-75113118660322332998040893743629118801271499864570772018825520487968706696219217110581661995954335938733491302603814347385630494395171010619502932556728233 : Int) * 783119670674 + (1 : Int) * 221353315234573567941382447715164157895119159995605089883271558006006273543276423855426475355242883985930130179250669519133393428152320000000000000000000000) * (221353315234573567941382447715164157895119159995605089883271558006006273543276423855426475355242883985930130179250669519133393428152320000000000000000000000 : Int) = (-75113118660039677200308136551781921168743443260436171480942358483686499907670796537693177458554594852996470558125287651203010440563491010619502932556728233 : Int) * 221353315234573567941382447715164157895119159995605089883271558006006273543276423855426475355242883985930130179250669519133393428152320000000000000000000000 * 783119670674 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G013082E0LogY * q11EdgeS003G013082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G013082E0LogY) * q11EdgeS003G013082E0LogP6) / ((1 : Rat) - (q11EdgeS003G013082E0LogY ^ 2))))) + ((q11EdgeS003G013082E0LogUp - q11EdgeS003G013082E0LogDown) / q11EdgeS003G013082E0LogDown)) = N3.frac (-75113118660039677200308136551781921168743443260436171480942358483686499907670796537693177458554594852996470558125287651203010440563491010619502932556728233) (221353315234573567941382447715164157895119159995605089883271558006006273543276423855426475355242883985930130179250669519133393428152320000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G013082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (221353315234573567941382447715164157895119159995605089883271558006006273543276423855426475355242883985930130179250669519133393428152320000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (221353315234573567941382447715164157895119159995605089883271558006006273543276423855426475355242883985930130179250669519133393428152320000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-75113118660039677200308136551781921168743443260436171480942358483686499907670796537693177458554594852996470558125287651203010440563491010619502932556728233 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 221353315234573567941382447715164157895119159995605089883271558006006273543276423855426475355242883985930130179250669519133393428152320000000000000000000000) * (221353315234573567941382447715164157895119159995605089883271558006006273543276423855426475355242883985930130179250669519133393428152320000000000000000000000 : Int) = (385178160427284695932184979510673436595111705854068986764924289058995096948197540754844782918617597620169302100349172324943400496923876407782532790746921047 : Int) * 221353315234573567941382447715164157895119159995605089883271558006006273543276423855426475355242883985930130179250669519133393428152320000000000000000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G013082E0LogY * q11EdgeS003G013082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G013082E0LogY) * q11EdgeS003G013082E0LogP6) / ((1 : Rat) - (q11EdgeS003G013082E0LogY ^ 2))))) + ((q11EdgeS003G013082E0LogUp - q11EdgeS003G013082E0LogDown) / q11EdgeS003G013082E0LogDown)) + ((q11EdgeS003G013082E0LogK : Rat) * L2.hi)) = N3.frac (385178160427284695932184979510673436595111705854068986764924289058995096948197540754844782918617597620169302100349172324943400496923876407782532790746921047) (221353315234573567941382447715164157895119159995605089883271558006006273543276423855426475355242883985930130179250669519133393428152320000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (44270663046914713588276489543032831579023831999121017976654311601201254708655284771085295071048576797186026035850133903826678685630464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1913266424858 : Int) * 44270663046914713588276489543032831579023831999121017976654311601201254708655284771085295071048576797186026035850133903826678685630464000000000000000000000 ≤ (77035632069855050977309324472032181449740960788140910644712416865608691350900875624497658205940197706008103769959691069043967410589553431766246756108406357 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15668046158043260894007794745505375173511477147771409923050005709459079212885283152270982243071082788010344375577877593907278570558805542833544702336172032 rfl
  have hInt115 : (77035632069855050977309324472032181449740960788140910644712416865608691350900875624497658205940197706008103769959691069043967410589553431766246756108406357 : Int) * 1099511627776 < ((1913266424858 : Int)+1) * 44270663046914713588276489543032831579023831999121017976654311601201254708655284771085295071048576797186026035850133903826678685630464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28602616888871452694268694797527456405512354851349608053604305891742175495770001618814312827977494009175681660272256309919400115071658457166455297663827967 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G013082E0LogY * q11EdgeS003G013082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G013082E0LogY) * q11EdgeS003G013082E0LogP6) / ((1 : Rat) - (q11EdgeS003G013082E0LogY ^ 2))))) + ((q11EdgeS003G013082E0LogK : Rat) * L2.lo))) = N3.frac (1913266424858) 1099511627776 := root129_rdn_cert (1913266424858 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (221353315234573567941382447715164157895119159995605089883271558006006273543276423855426475355242883985930130179250669519133393428152320000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1913266425246 : Int)-1) * 221353315234573567941382447715164157895119159995605089883271558006006273543276423855426475355242883985930130179250669519133393428152320000000000000000000000 < (385178160427284695932184979510673436595111705854068986764924289058995096948197540754844782918617597620169302100349172324943400496923876407782532790746921047 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 186894740995983086737511882309819870060939719207017212921963119127504709800233827214950782546136076668394617327617912854293598127497783374243151247124201471 rfl
  have hInt119 : (385178160427284695932184979510673436595111705854068986764924289058995096948197540754844782918617597620169302100349172324943400496923876407782532790746921047 : Int) * 1099511627776 ≤ (1913266425246 : Int) * 221353315234573567941382447715164157895119159995605089883271558006006273543276423855426475355242883985930130179250669519133393428152320000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34458574238590481203870565405344287834179440788587876961308438878501563743042596640475692809106807317535512851632756664839795300654536625756848752875798528 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G013082E0LogY * q11EdgeS003G013082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G013082E0LogY) * q11EdgeS003G013082E0LogP6) / ((1 : Rat) - (q11EdgeS003G013082E0LogY ^ 2))))) + ((q11EdgeS003G013082E0LogUp - q11EdgeS003G013082E0LogDown) / q11EdgeS003G013082E0LogDown)) + ((q11EdgeS003G013082E0LogK : Rat) * L2.hi))) = N3.frac (1913266425246) 1099511627776 := root129_rup_cert (1913266425246 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G013082E0LogPositive.lo = N3.frac (956633212429) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G013082E0LogPositive.hi = N3.frac (956633212623) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1913266424858 : Int) * 549755813888 = (956633212429 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G013082E0LogY * q11EdgeS003G013082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G013082E0LogY) * q11EdgeS003G013082E0LogP6) / ((1 : Rat) - (q11EdgeS003G013082E0LogY ^ 2))))) + ((q11EdgeS003G013082E0LogK : Rat) * L2.lo))) = q11EdgeS003G013082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1913266425246 : Int) * 549755813888 = (956633212623 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G013082E0LogY * q11EdgeS003G013082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G013082E0LogY) * q11EdgeS003G013082E0LogP6) / ((1 : Rat) - (q11EdgeS003G013082E0LogY ^ 2))))) + ((q11EdgeS003G013082E0LogUp - q11EdgeS003G013082E0LogDown) / q11EdgeS003G013082E0LogDown)) + ((q11EdgeS003G013082E0LogK : Rat) * L2.hi))) = q11EdgeS003G013082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G013082E0LogValue : QI := ⟨((956633212429 : Rat) / 549755813888), ((956633212623 : Rat) / 549755813888)⟩
theorem q11EdgeS003G013082E0LogValue_exact : logI q11EdgeS003G013082E0LogArgument = q11EdgeS003G013082E0LogValue := by
  refine q11LogI082_exact q11EdgeS003G013082E0LogArgument q11EdgeS003G013082E0LogK q11EdgeS003G013082E0LogPositive q11EdgeS003G013082E0LogValue q11EdgeS003G013082E0LogK_exact q11EdgeS003G013082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082E0LogArgument = N3.frac (9142407258109963820577482855049034029349121) (1604509416404629581060776268527628025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1604509416404629581060776268527628025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1604509416404629581060776268527628024999999 rfl
  have hInt7 : (0 : Int) * 1604509416404629581060776268527628025000000 < (9142407258109963820577482855049034029349121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9142407258109963820577482855049034029349120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G013082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G013082E0LogPositive.lo = N3.frac (956633212429) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G013082E0LogPositive.hi = N3.frac (956633212623) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G013082E0LogValue.lo = N3.frac (956633212429) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G013082E0LogValue.hi = N3.frac (956633212623) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (956633212429 : Int) * 549755813888 = (956633212429 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G013082E0LogPositive.lo = q11EdgeS003G013082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (956633212623 : Int) * 549755813888 = (956633212623 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G013082E0LogPositive.hi = q11EdgeS003G013082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G013082E0AtanMagnitude : Rat := ((3005492814552340495489 : Rat) / 330787242475000000000)
def q11EdgeS003G013082E0AtanReduced : Rat := ((330787242475000000000 : Rat) / 3005492814552340495489)
def q11EdgeS003G013082E0AtanRatio : Rat := ((330787242475000000000 : Rat) / 3005492814552340495489)
def q11EdgeS003G013082E0AtanDown : Rat := ((60506619357 : Rat) / 549755813888)
def q11EdgeS003G013082E0AtanUp : Rat := ((121013238715 : Rat) / 1099511627776)
def q11EdgeS003G013082E0AtanIndex : Nat := 0
theorem q11EdgeS003G013082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G013082E0AtanArgument = q11EdgeS003G013082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS003G013082E0AtanArgument = N3.frac (3005492814552340495489) (330787242475000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (330787242475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 330787242474999999999 rfl
  have hInt5 : (0 : Int) * 330787242475000000000 ≤ (3005492814552340495489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3005492814552340495489 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G013082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G013082E0AtanMagnitude = N3.frac (3005492814552340495489) (330787242475000000000) := rfl
  have hInt8 : (330787242475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (330787242475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3005492814552340495489 : Int) * 330787242475000000000 = (3005492814552340495489 : Int) * 330787242475000000000 := rfl
  have hBridge11 : q11EdgeS003G013082E0AtanArgument = q11EdgeS003G013082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G013082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS003G013082E0AtanMagnitude = q11EdgeS003G013082E0AtanReduced := by
  have hBridge1 : q11EdgeS003G013082E0AtanMagnitude = N3.frac (3005492814552340495489) (330787242475000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (330787242475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 330787242474999999999 rfl
  have hInt5 : (1 : Int) * 330787242475000000000 < (3005492814552340495489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2674705572077340495488 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G013082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (330787242475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3005492814552340495489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3005492814552340495489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 330787242475000000000 * (3005492814552340495489 : Int) = (330787242475000000000 : Int) * 1 * (3005492814552340495489 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G013082E0AtanMagnitude) = N3.frac (330787242475000000000) (3005492814552340495489) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G013082E0AtanReduced = N3.frac (330787242475000000000) (3005492814552340495489) := rfl
  have hInt14 : (3005492814552340495489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3005492814552340495489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (330787242475000000000 : Int) * 3005492814552340495489 = (330787242475000000000 : Int) * 3005492814552340495489 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G013082E0AtanMagnitude) = q11EdgeS003G013082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G013082E0AtanIndex_exact : atIdx q11EdgeS003G013082E0AtanReduced = q11EdgeS003G013082E0AtanIndex := by
  have hBridge1 : q11EdgeS003G013082E0AtanReduced = N3.frac (330787242475000000000) (3005492814552340495489) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3005492814552340495489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3005492814552340495488 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (330787242475000000000 : Int) * 8 < (1 : Int) * 3005492814552340495489 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 359194874752340495488 rfl
  have hBridge13 : q11EdgeS003G013082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G013082E0AtanIndex]
theorem q11EdgeS003G013082E0AtanRatio_exact : (q11EdgeS003G013082E0AtanReduced - (q11EdgeS003G013082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS003G013082E0AtanReduced * ((q11EdgeS003G013082E0AtanIndex : Rat) / 4)) = q11EdgeS003G013082E0AtanRatio := by
  have hBridge1 : q11EdgeS003G013082E0AtanReduced = N3.frac (330787242475000000000) (3005492814552340495489) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G013082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G013082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G013082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G013082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3005492814552340495489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3005492814552340495489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((330787242475000000000 : Int) * 1 - (0 : Int) * 3005492814552340495489) * (3005492814552340495489 : Int) = (330787242475000000000 : Int) * 3005492814552340495489 * 1 := rfl
  have hBridge16 : (q11EdgeS003G013082E0AtanReduced - ((q11EdgeS003G013082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (330787242475000000000) (3005492814552340495489) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3005492814552340495489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (330787242475000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3005492814552340495489 * 1 := rfl
  have hBridge22 : (q11EdgeS003G013082E0AtanReduced * ((q11EdgeS003G013082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G013082E0AtanReduced * ((q11EdgeS003G013082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3005492814552340495489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3005492814552340495489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (330787242475000000000 : Int) * 1 * (3005492814552340495489 : Int) = (330787242475000000000 : Int) * 3005492814552340495489 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G013082E0AtanReduced - ((q11EdgeS003G013082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G013082E0AtanReduced * ((q11EdgeS003G013082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (330787242475000000000) (3005492814552340495489) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G013082E0AtanRatio = N3.frac (330787242475000000000) (3005492814552340495489) := rfl
  have hInt35 : (3005492814552340495489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3005492814552340495489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (330787242475000000000 : Int) * 3005492814552340495489 = (330787242475000000000 : Int) * 3005492814552340495489 := rfl
  have hBridge38 : ((q11EdgeS003G013082E0AtanReduced - ((q11EdgeS003G013082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G013082E0AtanReduced * ((q11EdgeS003G013082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G013082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G013082E0AtanDown_exact : rdn q11EdgeS003G013082E0AtanRatio = q11EdgeS003G013082E0AtanDown := by
  have hBridge1 : q11EdgeS003G013082E0AtanRatio = N3.frac (330787242475000000000) (3005492814552340495489) := rfl
  have hInt2 : 0 < (3005492814552340495489 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (121013238714 : Int) * 3005492814552340495489 ≤ (330787242475000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 587543557580602838854 rfl
  have hInt4 : (330787242475000000000 : Int) * 1099511627776 < ((121013238714 : Int)+1) * 3005492814552340495489 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2417949256971737656634 rfl
  have hBridge5 : (rdn q11EdgeS003G013082E0AtanRatio) = N3.frac (121013238714) 1099511627776 := root129_rdn_cert (121013238714 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G013082E0AtanDown = N3.frac (60506619357) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (121013238714 : Int) * 549755813888 = (60506619357 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G013082E0AtanRatio) = q11EdgeS003G013082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G013082E0AtanUp_exact : rup q11EdgeS003G013082E0AtanRatio = q11EdgeS003G013082E0AtanUp := by
  have hBridge1 : q11EdgeS003G013082E0AtanRatio = N3.frac (330787242475000000000) (3005492814552340495489) := rfl
  have hInt2 : 0 < (3005492814552340495489 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((121013238715 : Int)-1) * 3005492814552340495489 < (330787242475000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 587543557580602838853 rfl
  have hInt4 : (330787242475000000000 : Int) * 1099511627776 ≤ (121013238715 : Int) * 3005492814552340495489 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2417949256971737656635 rfl
  have hBridge5 : (rup q11EdgeS003G013082E0AtanRatio) = N3.frac (121013238715) 1099511627776 := root129_rup_cert (121013238715 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G013082E0AtanUp = N3.frac (121013238715) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (121013238715 : Int) * 1099511627776 = (121013238715 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G013082E0AtanRatio) = q11EdgeS003G013082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G013082E0AtanH0 : Rat := ((966973519386845014863372193910159343408139967629228340496579748482717336438279003395368668840232366623308678683928812453 : Rat) / (385 * 2 ^ 390))
def q11EdgeS003G013082E0AtanH1 : Rat := ((3189177075531654329861954430435076647430123384421471856345778664082470792701518806077670249735689 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS003G013082E0AtanH2 : Rat := ((2107516648198478949742193983910951951673017529969985157242837322302067093 : Rat) / (385 * 2 ^ 234))
def q11EdgeS003G013082E0AtanH3 : Rat := ((995409606838540603957271331991331978004412772535 : Rat) / (77 * 2 ^ 156))
def q11EdgeS003G013082E0AtanH4 : Rat := ((3291596545066114246600943 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G013082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G013082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G013082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G013082E0AtanP1 : Rat := ((3661050986012887093449 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G013082E0AtanP2 : Rat := ((13403294322185932808356437258605563258715601 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G013082E0AtanP3 : Rat := ((49070143894059740489817544895119558768458479407778934913801197849 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G013082E0AtanP4 : Rat := ((179648298687141663993069270330057694951173020393786537514006189704830373910488200791201 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G013082E0AtanP5 : Rat := ((657701581044097638896642007946738311712952904757667613645160659516873431280832074003270474178994083023942249 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G013082E0AtanP6 : Rat := ((2407879021783728432099293508544767414389390198172416423343230545888985772173705926531319699417850458275336870609255122267242226801 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G013082E0AtanH6_exact : hsum (-q11EdgeS003G013082E0AtanDown ^ 2) 6 0 = q11EdgeS003G013082E0AtanH6 := by
  have hBridge1 : q11EdgeS003G013082E0AtanDown = N3.frac (60506619357) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60506619357 : Int) * (60506619357 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3661050986012887093449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G013082E0AtanDown * q11EdgeS003G013082E0AtanDown) = N3.frac (3661050986012887093449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082E0AtanDown ^ 2) = (q11EdgeS003G013082E0AtanDown * q11EdgeS003G013082E0AtanDown) := pow_two q11EdgeS003G013082E0AtanDown
  have hBridge8 : (q11EdgeS003G013082E0AtanDown ^ 2) = N3.frac (3661050986012887093449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082E0AtanDown ^ 2)) = N3.frac (-3661050986012887093449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3661050986012887093449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G013082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G013082E0AtanH5_exact : hsum (-q11EdgeS003G013082E0AtanDown ^ 2) 5 1 = q11EdgeS003G013082E0AtanH5 := by
  have hBridge1 : q11EdgeS003G013082E0AtanDown = N3.frac (60506619357) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60506619357 : Int) * (60506619357 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3661050986012887093449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G013082E0AtanDown * q11EdgeS003G013082E0AtanDown) = N3.frac (3661050986012887093449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082E0AtanDown ^ 2) = (q11EdgeS003G013082E0AtanDown * q11EdgeS003G013082E0AtanDown) := pow_two q11EdgeS003G013082E0AtanDown
  have hBridge8 : (q11EdgeS003G013082E0AtanDown ^ 2) = N3.frac (3661050986012887093449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082E0AtanDown ^ 2)) = N3.frac (-3661050986012887093449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3661050986012887093449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3661050986012887093449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G013082E0AtanDown ^ 2)) * q11EdgeS003G013082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G013082E0AtanDown ^ 2)) * q11EdgeS003G013082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G013082E0AtanDown ^ 2)) * q11EdgeS003G013082E0AtanH6)) = q11EdgeS003G013082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082E0AtanDown ^ 2) 5 0 q11EdgeS003G013082E0AtanH6 q11EdgeS003G013082E0AtanH5 q11EdgeS003G013082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_88d4fccf8b693f6b : q11EdgeS003G013082E0AtanH4 = N3.frac (3291596545066114246600943) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G013082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082E0AtanH4_exact : hsum (-q11EdgeS003G013082E0AtanDown ^ 2) 4 2 = q11EdgeS003G013082E0AtanH4 := by
  have hBridge1 : q11EdgeS003G013082E0AtanDown = N3.frac (60506619357) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60506619357 : Int) * (60506619357 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3661050986012887093449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G013082E0AtanDown * q11EdgeS003G013082E0AtanDown) = N3.frac (3661050986012887093449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082E0AtanDown ^ 2) = (q11EdgeS003G013082E0AtanDown * q11EdgeS003G013082E0AtanDown) := pow_two q11EdgeS003G013082E0AtanDown
  have hBridge8 : (q11EdgeS003G013082E0AtanDown ^ 2) = N3.frac (3661050986012887093449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082E0AtanDown ^ 2)) = N3.frac (-3661050986012887093449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3661050986012887093449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082E0AtanH4 = N3.frac (3291596545066114246600943) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_88d4fccf8b693f6b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3661050986012887093449 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-3661050986012887093449 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G013082E0AtanDown ^ 2)) * q11EdgeS003G013082E0AtanH5) = N3.frac (-3661050986012887093449) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-3661050986012887093449 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3291596545066114246600943 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G013082E0AtanDown ^ 2)) * q11EdgeS003G013082E0AtanH5)) = N3.frac (3291596545066114246600943) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3291596545066114246600943 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3291596545066114246600943 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G013082E0AtanDown ^ 2)) * q11EdgeS003G013082E0AtanH5)) = q11EdgeS003G013082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082E0AtanDown ^ 2) 4 1 q11EdgeS003G013082E0AtanH5 q11EdgeS003G013082E0AtanH4 q11EdgeS003G013082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_bbf340fef2dfd4ec : q11EdgeS003G013082E0AtanH3 = N3.frac (995409606838540603957271331991331978004412772535) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G013082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082E0AtanH3_exact : hsum (-q11EdgeS003G013082E0AtanDown ^ 2) 3 3 = q11EdgeS003G013082E0AtanH3 := by
  have hBridge1 : q11EdgeS003G013082E0AtanDown = N3.frac (60506619357) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60506619357 : Int) * (60506619357 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3661050986012887093449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G013082E0AtanDown * q11EdgeS003G013082E0AtanDown) = N3.frac (3661050986012887093449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082E0AtanDown ^ 2) = (q11EdgeS003G013082E0AtanDown * q11EdgeS003G013082E0AtanDown) := pow_two q11EdgeS003G013082E0AtanDown
  have hBridge8 : (q11EdgeS003G013082E0AtanDown ^ 2) = N3.frac (3661050986012887093449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082E0AtanDown ^ 2)) = N3.frac (-3661050986012887093449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3661050986012887093449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082E0AtanH3 = N3.frac (995409606838540603957271331991331978004412772535) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_bbf340fef2dfd4ec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082E0AtanH4 = N3.frac (3291596545066114246600943) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_88d4fccf8b693f6b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3661050986012887093449 : Int) * (3291596545066114246600943 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-1338966975207878901108855785873228287005835823 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G013082E0AtanDown ^ 2)) * q11EdgeS003G013082E0AtanH4) = N3.frac (-1338966975207878901108855785873228287005835823) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-1338966975207878901108855785873228287005835823 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (995409606838540603957271331991331978004412772535 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G013082E0AtanDown ^ 2)) * q11EdgeS003G013082E0AtanH4)) = N3.frac (995409606838540603957271331991331978004412772535) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (995409606838540603957271331991331978004412772535 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (995409606838540603957271331991331978004412772535 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G013082E0AtanDown ^ 2)) * q11EdgeS003G013082E0AtanH4)) = q11EdgeS003G013082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082E0AtanDown ^ 2) 3 2 q11EdgeS003G013082E0AtanH4 q11EdgeS003G013082E0AtanH3 q11EdgeS003G013082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2cb505e15e4c81af : q11EdgeS003G013082E0AtanH2 = N3.frac (2107516648198478949742193983910951951673017529969985157242837322302067093) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G013082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082E0AtanH2_exact : hsum (-q11EdgeS003G013082E0AtanDown ^ 2) 2 4 = q11EdgeS003G013082E0AtanH2 := by
  have hBridge1 : q11EdgeS003G013082E0AtanDown = N3.frac (60506619357) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60506619357 : Int) * (60506619357 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3661050986012887093449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G013082E0AtanDown * q11EdgeS003G013082E0AtanDown) = N3.frac (3661050986012887093449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082E0AtanDown ^ 2) = (q11EdgeS003G013082E0AtanDown * q11EdgeS003G013082E0AtanDown) := pow_two q11EdgeS003G013082E0AtanDown
  have hBridge8 : (q11EdgeS003G013082E0AtanDown ^ 2) = N3.frac (3661050986012887093449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082E0AtanDown ^ 2)) = N3.frac (-3661050986012887093449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3661050986012887093449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082E0AtanH2 = N3.frac (2107516648198478949742193983910951951673017529969985157242837322302067093) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2cb505e15e4c81af
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082E0AtanH3 = N3.frac (995409606838540603957271331991331978004412772535) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_bbf340fef2dfd4ec
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3661050986012887093449 : Int) * (995409606838540603957271331991331978004412772535 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-3644245322602939357542164334074377536384806691698780349444027725623215 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G013082E0AtanDown ^ 2)) * q11EdgeS003G013082E0AtanH3) = N3.frac (-3644245322602939357542164334074377536384806691698780349444027725623215) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-3644245322602939357542164334074377536384806691698780349444027725623215 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2107516648198478949742193983910951951673017529969985157242837322302067093 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G013082E0AtanDown ^ 2)) * q11EdgeS003G013082E0AtanH3)) = N3.frac (2107516648198478949742193983910951951673017529969985157242837322302067093) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2107516648198478949742193983910951951673017529969985157242837322302067093 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2107516648198478949742193983910951951673017529969985157242837322302067093 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G013082E0AtanDown ^ 2)) * q11EdgeS003G013082E0AtanH3)) = q11EdgeS003G013082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082E0AtanDown ^ 2) 2 3 q11EdgeS003G013082E0AtanH3 q11EdgeS003G013082E0AtanH2 q11EdgeS003G013082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_63cfd0ae621b20dc : q11EdgeS003G013082E0AtanH1 = N3.frac (3189177075531654329861954430435076647430123384421471856345778664082470792701518806077670249735689) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G013082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082E0AtanH1_exact : hsum (-q11EdgeS003G013082E0AtanDown ^ 2) 1 5 = q11EdgeS003G013082E0AtanH1 := by
  have hBridge1 : q11EdgeS003G013082E0AtanDown = N3.frac (60506619357) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60506619357 : Int) * (60506619357 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3661050986012887093449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G013082E0AtanDown * q11EdgeS003G013082E0AtanDown) = N3.frac (3661050986012887093449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082E0AtanDown ^ 2) = (q11EdgeS003G013082E0AtanDown * q11EdgeS003G013082E0AtanDown) := pow_two q11EdgeS003G013082E0AtanDown
  have hBridge8 : (q11EdgeS003G013082E0AtanDown ^ 2) = N3.frac (3661050986012887093449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082E0AtanDown ^ 2)) = N3.frac (-3661050986012887093449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3661050986012887093449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082E0AtanH1 = N3.frac (3189177075531654329861954430435076647430123384421471856345778664082470792701518806077670249735689) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_63cfd0ae621b20dc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082E0AtanH2 = N3.frac (2107516648198478949742193983910951951673017529969985157242837322302067093) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2cb505e15e4c81af
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3661050986012887093449 : Int) * (2107516648198478949742193983910951951673017529969985157242837322302067093 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-7715725902925616246644560786325445807200071217987657819129792977138113924424215368433358773757 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G013082E0AtanDown ^ 2)) * q11EdgeS003G013082E0AtanH2) = N3.frac (-7715725902925616246644560786325445807200071217987657819129792977138113924424215368433358773757) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-7715725902925616246644560786325445807200071217987657819129792977138113924424215368433358773757 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3189177075531654329861954430435076647430123384421471856345778664082470792701518806077670249735689 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G013082E0AtanDown ^ 2)) * q11EdgeS003G013082E0AtanH2)) = N3.frac (3189177075531654329861954430435076647430123384421471856345778664082470792701518806077670249735689) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3189177075531654329861954430435076647430123384421471856345778664082470792701518806077670249735689 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3189177075531654329861954430435076647430123384421471856345778664082470792701518806077670249735689 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G013082E0AtanDown ^ 2)) * q11EdgeS003G013082E0AtanH2)) = q11EdgeS003G013082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082E0AtanDown ^ 2) 1 4 q11EdgeS003G013082E0AtanH2 q11EdgeS003G013082E0AtanH1 q11EdgeS003G013082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ff71450301b0ba13 : q11EdgeS003G013082E0AtanH0 = N3.frac (966973519386845014863372193910159343408139967629228340496579748482717336438279003395368668840232366623308678683928812453) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G013082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082E0AtanH0_exact : hsum (-q11EdgeS003G013082E0AtanDown ^ 2) 0 6 = q11EdgeS003G013082E0AtanH0 := by
  have hBridge1 : q11EdgeS003G013082E0AtanDown = N3.frac (60506619357) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60506619357 : Int) * (60506619357 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3661050986012887093449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G013082E0AtanDown * q11EdgeS003G013082E0AtanDown) = N3.frac (3661050986012887093449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082E0AtanDown ^ 2) = (q11EdgeS003G013082E0AtanDown * q11EdgeS003G013082E0AtanDown) := pow_two q11EdgeS003G013082E0AtanDown
  have hBridge8 : (q11EdgeS003G013082E0AtanDown ^ 2) = N3.frac (3661050986012887093449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082E0AtanDown ^ 2)) = N3.frac (-3661050986012887093449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3661050986012887093449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082E0AtanH0 = N3.frac (966973519386845014863372193910159343408139967629228340496579748482717336438279003395368668840232366623308678683928812453) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ff71450301b0ba13
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082E0AtanH1 = N3.frac (3189177075531654329861954430435076647430123384421471856345778664082470792701518806077670249735689) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_63cfd0ae621b20dc
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3661050986012887093449 : Int) * (3189177075531654329861954430435076647430123384421471856345778664082470792701518806077670249735689 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-3891913292314952927183354157379300749024807995040265401666200997897248011412266069878851680131954766166634997231133787 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G013082E0AtanDown ^ 2)) * q11EdgeS003G013082E0AtanH1) = N3.frac (-3891913292314952927183354157379300749024807995040265401666200997897248011412266069878851680131954766166634997231133787) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-3891913292314952927183354157379300749024807995040265401666200997897248011412266069878851680131954766166634997231133787 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (966973519386845014863372193910159343408139967629228340496579748482717336438279003395368668840232366623308678683928812453 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G013082E0AtanDown ^ 2)) * q11EdgeS003G013082E0AtanH1)) = N3.frac (966973519386845014863372193910159343408139967629228340496579748482717336438279003395368668840232366623308678683928812453) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (966973519386845014863372193910159343408139967629228340496579748482717336438279003395368668840232366623308678683928812453 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (966973519386845014863372193910159343408139967629228340496579748482717336438279003395368668840232366623308678683928812453 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G013082E0AtanDown ^ 2)) * q11EdgeS003G013082E0AtanH1)) = q11EdgeS003G013082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082E0AtanDown ^ 2) 0 5 q11EdgeS003G013082E0AtanH1 q11EdgeS003G013082E0AtanH0 q11EdgeS003G013082E0AtanH1_exact hBridge33
theorem q11EdgeS003G013082E0AtanP0_exact : (q11EdgeS003G013082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G013082E0AtanP0 := by
  have hBridge1 : q11EdgeS003G013082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G013082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6888317bc43babb4 : q11EdgeS003G013082E0AtanP1 = N3.frac (3661050986012887093449) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G013082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082E0AtanP1_exact : (q11EdgeS003G013082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G013082E0AtanP1 := by
  have hBridge1 : q11EdgeS003G013082E0AtanP1 = N3.frac (3661050986012887093449) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6888317bc43babb4
  have hBridge2 : q11EdgeS003G013082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G013082E0AtanDown = N3.frac (60506619357) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (60506619357 : Int) * (60506619357 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3661050986012887093449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G013082E0AtanDown * q11EdgeS003G013082E0AtanDown) = N3.frac (3661050986012887093449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082E0AtanDown ^ 2) = (q11EdgeS003G013082E0AtanDown * q11EdgeS003G013082E0AtanDown) := pow_two q11EdgeS003G013082E0AtanDown
  have hBridge10 : (q11EdgeS003G013082E0AtanDown ^ 2) = N3.frac (3661050986012887093449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3661050986012887093449 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3661050986012887093449 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082E0AtanP0 * (q11EdgeS003G013082E0AtanDown ^ 2)) = N3.frac (3661050986012887093449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3661050986012887093449 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (3661050986012887093449 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082E0AtanP0 * (q11EdgeS003G013082E0AtanDown ^ 2)) = q11EdgeS003G013082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082E0AtanDown ^ 2) 0 q11EdgeS003G013082E0AtanP0 q11EdgeS003G013082E0AtanP1 q11EdgeS003G013082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_70aebce1663eb735 : q11EdgeS003G013082E0AtanP2 = N3.frac (13403294322185932808356437258605563258715601) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G013082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082E0AtanP2_exact : (q11EdgeS003G013082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G013082E0AtanP2 := by
  have hBridge1 : q11EdgeS003G013082E0AtanP2 = N3.frac (13403294322185932808356437258605563258715601) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_70aebce1663eb735
  have hBridge2 : q11EdgeS003G013082E0AtanP1 = N3.frac (3661050986012887093449) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6888317bc43babb4
  have hBridge3 : q11EdgeS003G013082E0AtanDown = N3.frac (60506619357) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (60506619357 : Int) * (60506619357 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3661050986012887093449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G013082E0AtanDown * q11EdgeS003G013082E0AtanDown) = N3.frac (3661050986012887093449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082E0AtanDown ^ 2) = (q11EdgeS003G013082E0AtanDown * q11EdgeS003G013082E0AtanDown) := pow_two q11EdgeS003G013082E0AtanDown
  have hBridge10 : (q11EdgeS003G013082E0AtanDown ^ 2) = N3.frac (3661050986012887093449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3661050986012887093449 : Int) * (3661050986012887093449 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (13403294322185932808356437258605563258715601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082E0AtanP1 * (q11EdgeS003G013082E0AtanDown ^ 2)) = N3.frac (13403294322185932808356437258605563258715601) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13403294322185932808356437258605563258715601 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (13403294322185932808356437258605563258715601 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082E0AtanP1 * (q11EdgeS003G013082E0AtanDown ^ 2)) = q11EdgeS003G013082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082E0AtanDown ^ 2) 1 q11EdgeS003G013082E0AtanP1 q11EdgeS003G013082E0AtanP2 q11EdgeS003G013082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3380d4b89f47d3e9 : q11EdgeS003G013082E0AtanP3 = N3.frac (49070143894059740489817544895119558768458479407778934913801197849) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G013082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082E0AtanP3_exact : (q11EdgeS003G013082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G013082E0AtanP3 := by
  have hBridge1 : q11EdgeS003G013082E0AtanP3 = N3.frac (49070143894059740489817544895119558768458479407778934913801197849) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3380d4b89f47d3e9
  have hBridge2 : q11EdgeS003G013082E0AtanP2 = N3.frac (13403294322185932808356437258605563258715601) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_70aebce1663eb735
  have hBridge3 : q11EdgeS003G013082E0AtanDown = N3.frac (60506619357) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (60506619357 : Int) * (60506619357 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3661050986012887093449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G013082E0AtanDown * q11EdgeS003G013082E0AtanDown) = N3.frac (3661050986012887093449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082E0AtanDown ^ 2) = (q11EdgeS003G013082E0AtanDown * q11EdgeS003G013082E0AtanDown) := pow_two q11EdgeS003G013082E0AtanDown
  have hBridge10 : (q11EdgeS003G013082E0AtanDown ^ 2) = N3.frac (3661050986012887093449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13403294322185932808356437258605563258715601 : Int) * (3661050986012887093449 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (49070143894059740489817544895119558768458479407778934913801197849 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082E0AtanP2 * (q11EdgeS003G013082E0AtanDown ^ 2)) = N3.frac (49070143894059740489817544895119558768458479407778934913801197849) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (49070143894059740489817544895119558768458479407778934913801197849 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (49070143894059740489817544895119558768458479407778934913801197849 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082E0AtanP2 * (q11EdgeS003G013082E0AtanDown ^ 2)) = q11EdgeS003G013082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082E0AtanDown ^ 2) 2 q11EdgeS003G013082E0AtanP2 q11EdgeS003G013082E0AtanP3 q11EdgeS003G013082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e7323d2f5b8ab387 : q11EdgeS003G013082E0AtanP4 = N3.frac (179648298687141663993069270330057694951173020393786537514006189704830373910488200791201) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G013082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082E0AtanP4_exact : (q11EdgeS003G013082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G013082E0AtanP4 := by
  have hBridge1 : q11EdgeS003G013082E0AtanP4 = N3.frac (179648298687141663993069270330057694951173020393786537514006189704830373910488200791201) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e7323d2f5b8ab387
  have hBridge2 : q11EdgeS003G013082E0AtanP3 = N3.frac (49070143894059740489817544895119558768458479407778934913801197849) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3380d4b89f47d3e9
  have hBridge3 : q11EdgeS003G013082E0AtanDown = N3.frac (60506619357) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (60506619357 : Int) * (60506619357 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3661050986012887093449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G013082E0AtanDown * q11EdgeS003G013082E0AtanDown) = N3.frac (3661050986012887093449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082E0AtanDown ^ 2) = (q11EdgeS003G013082E0AtanDown * q11EdgeS003G013082E0AtanDown) := pow_two q11EdgeS003G013082E0AtanDown
  have hBridge10 : (q11EdgeS003G013082E0AtanDown ^ 2) = N3.frac (3661050986012887093449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (49070143894059740489817544895119558768458479407778934913801197849 : Int) * (3661050986012887093449 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (179648298687141663993069270330057694951173020393786537514006189704830373910488200791201 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082E0AtanP3 * (q11EdgeS003G013082E0AtanDown ^ 2)) = N3.frac (179648298687141663993069270330057694951173020393786537514006189704830373910488200791201) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (179648298687141663993069270330057694951173020393786537514006189704830373910488200791201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (179648298687141663993069270330057694951173020393786537514006189704830373910488200791201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082E0AtanP3 * (q11EdgeS003G013082E0AtanDown ^ 2)) = q11EdgeS003G013082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082E0AtanDown ^ 2) 3 q11EdgeS003G013082E0AtanP3 q11EdgeS003G013082E0AtanP4 q11EdgeS003G013082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5fad3c50217b8789 : q11EdgeS003G013082E0AtanP5 = N3.frac (657701581044097638896642007946738311712952904757667613645160659516873431280832074003270474178994083023942249) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G013082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082E0AtanP5_exact : (q11EdgeS003G013082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G013082E0AtanP5 := by
  have hBridge1 : q11EdgeS003G013082E0AtanP5 = N3.frac (657701581044097638896642007946738311712952904757667613645160659516873431280832074003270474178994083023942249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5fad3c50217b8789
  have hBridge2 : q11EdgeS003G013082E0AtanP4 = N3.frac (179648298687141663993069270330057694951173020393786537514006189704830373910488200791201) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e7323d2f5b8ab387
  have hBridge3 : q11EdgeS003G013082E0AtanDown = N3.frac (60506619357) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (60506619357 : Int) * (60506619357 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3661050986012887093449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G013082E0AtanDown * q11EdgeS003G013082E0AtanDown) = N3.frac (3661050986012887093449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082E0AtanDown ^ 2) = (q11EdgeS003G013082E0AtanDown * q11EdgeS003G013082E0AtanDown) := pow_two q11EdgeS003G013082E0AtanDown
  have hBridge10 : (q11EdgeS003G013082E0AtanDown ^ 2) = N3.frac (3661050986012887093449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (179648298687141663993069270330057694951173020393786537514006189704830373910488200791201 : Int) * (3661050986012887093449 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (657701581044097638896642007946738311712952904757667613645160659516873431280832074003270474178994083023942249 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082E0AtanP4 * (q11EdgeS003G013082E0AtanDown ^ 2)) = N3.frac (657701581044097638896642007946738311712952904757667613645160659516873431280832074003270474178994083023942249) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (657701581044097638896642007946738311712952904757667613645160659516873431280832074003270474178994083023942249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (657701581044097638896642007946738311712952904757667613645160659516873431280832074003270474178994083023942249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082E0AtanP4 * (q11EdgeS003G013082E0AtanDown ^ 2)) = q11EdgeS003G013082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082E0AtanDown ^ 2) 4 q11EdgeS003G013082E0AtanP4 q11EdgeS003G013082E0AtanP5 q11EdgeS003G013082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_37fa2dfdc3fb76de : q11EdgeS003G013082E0AtanP6 = N3.frac (2407879021783728432099293508544767414389390198172416423343230545888985772173705926531319699417850458275336870609255122267242226801) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G013082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082E0AtanP6_exact : (q11EdgeS003G013082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G013082E0AtanP6 := by
  have hBridge1 : q11EdgeS003G013082E0AtanP6 = N3.frac (2407879021783728432099293508544767414389390198172416423343230545888985772173705926531319699417850458275336870609255122267242226801) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_37fa2dfdc3fb76de
  have hBridge2 : q11EdgeS003G013082E0AtanP5 = N3.frac (657701581044097638896642007946738311712952904757667613645160659516873431280832074003270474178994083023942249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5fad3c50217b8789
  have hBridge3 : q11EdgeS003G013082E0AtanDown = N3.frac (60506619357) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (60506619357 : Int) * (60506619357 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3661050986012887093449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G013082E0AtanDown * q11EdgeS003G013082E0AtanDown) = N3.frac (3661050986012887093449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082E0AtanDown ^ 2) = (q11EdgeS003G013082E0AtanDown * q11EdgeS003G013082E0AtanDown) := pow_two q11EdgeS003G013082E0AtanDown
  have hBridge10 : (q11EdgeS003G013082E0AtanDown ^ 2) = N3.frac (3661050986012887093449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (657701581044097638896642007946738311712952904757667613645160659516873431280832074003270474178994083023942249 : Int) * (3661050986012887093449 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (2407879021783728432099293508544767414389390198172416423343230545888985772173705926531319699417850458275336870609255122267242226801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082E0AtanP5 * (q11EdgeS003G013082E0AtanDown ^ 2)) = N3.frac (2407879021783728432099293508544767414389390198172416423343230545888985772173705926531319699417850458275336870609255122267242226801) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2407879021783728432099293508544767414389390198172416423343230545888985772173705926531319699417850458275336870609255122267242226801 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (2407879021783728432099293508544767414389390198172416423343230545888985772173705926531319699417850458275336870609255122267242226801 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082E0AtanP5 * (q11EdgeS003G013082E0AtanDown ^ 2)) = q11EdgeS003G013082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082E0AtanDown ^ 2) 5 q11EdgeS003G013082E0AtanP5 q11EdgeS003G013082E0AtanP6 q11EdgeS003G013082E0AtanP5_exact hBridge19
def q11EdgeS003G013082E0AtanSeries : QI := ⟨((229879626986226924929939600482979365905951561174754864063020603929540297485993060521648231043741452163911311661848263282723278104659199475230382173513812467 : Rat) / (5005 * 2 ^ 507)), ((229879626988246377716422649332779460515322048948978557737510454350680327112803051813273340304892914529823877791284082833090242400031297926860108274448233997 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS003G013082E0AtanShifted : QI := ⟨((229879626986226924929939600482979365905951561174754864063020603929540297485993060521648231043741452163911311661848263282723278104659199475230382173513812467 : Rat) / (5005 * 2 ^ 507)), ((229879626988246377716422649332779460515322048948978557737510454350680327112803051813273340304892914529823877791284082833090242400031297926860108274448233997 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS003G013082E0AtanPositive : QI := ⟨((58444639353296955258936555649805481974775050611055287201052278495332563216614597424442620913848494591468241876296351147433982879189757030867156672292482635774952988639719 : Rat) / (95462799072265625 * 2 ^ 507)), ((58444639353335473264249825715971654312257440767059274690349576892835942556986356270762022560229775793786712962591939750387944910019558568783081713817411713324475807006233 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS003G013082E0AtanValue : QI := ⟨((1606580693861 : Rat) / 1099511627776), ((1606580693863 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_dfd04ea0a234719f : q11EdgeS003G013082E0AtanSeries.lo = N3.frac (229879626986226924929939600482979365905951561174754864063020603929540297485993060521648231043741452163911311661848263282723278104659199475230382173513812467) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G013082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2eaa5f13a561ffba : q11EdgeS003G013082E0AtanSeries.hi = N3.frac (229879626988246377716422649332779460515322048948978557737510454350680327112803051813273340304892914529823877791284082833090242400031297926860108274448233997) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G013082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082E0AtanSeries_exact : atser q11EdgeS003G013082E0AtanRatio = q11EdgeS003G013082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G013082E0AtanRatio q11EdgeS003G013082E0AtanDown q11EdgeS003G013082E0AtanUp q11EdgeS003G013082E0AtanH0 q11EdgeS003G013082E0AtanP6 q11EdgeS003G013082E0AtanSeries
    q11EdgeS003G013082E0AtanDown_exact q11EdgeS003G013082E0AtanUp_exact q11EdgeS003G013082E0AtanH0_exact q11EdgeS003G013082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082E0AtanDown = N3.frac (60506619357) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G013082E0AtanUp = N3.frac (121013238715) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G013082E0AtanH0 = N3.frac (966973519386845014863372193910159343408139967629228340496579748482717336438279003395368668840232366623308678683928812453) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ff71450301b0ba13
  have hBridge7 : q11EdgeS003G013082E0AtanP6 = N3.frac (2407879021783728432099293508544767414389390198172416423343230545888985772173705926531319699417850458275336870609255122267242226801) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_37fa2dfdc3fb76de
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (60506619357 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60506619357 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G013082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (60506619357 : Int) * (966973519386845014863372193910159343408139967629228340496579748482717336438279003395368668840232366623308678683928812453 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (58508298665838491347491068698340004846813372116720020906063339201838576168895853782608882622199726454707809625043100368378712452721 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G013082E0AtanDown * q11EdgeS003G013082E0AtanH0) = N3.frac (58508298665838491347491068698340004846813372116720020906063339201838576168895853782608882622199726454707809625043100368378712452721) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (60506619357 : Int) * (2407879021783728432099293508544767414389390198172416423343230545888985772173705926531319699417850458275336870609255122267242226801 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (145692619428773567417290372750139268936555917300165197584124220002800183295703146980685568391551532170013818730901760364326520247165170786957 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G013082E0AtanDown * q11EdgeS003G013082E0AtanP6) = N3.frac (145692619428773567417290372750139268936555917300165197584124220002800183295703146980685568391551532170013818730901760364326520247165170786957) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (145692619428773567417290372750139268936555917300165197584124220002800183295703146980685568391551532170013818730901760364326520247165170786957 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (145692619428773567417290372750139268936555917300165197584124220002800183295703146980685568391551532170013818730901760364326520247165170786957 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G013082E0AtanDown * q11EdgeS003G013082E0AtanP6) / (13 : Rat)) = N3.frac (145692619428773567417290372750139268936555917300165197584124220002800183295703146980685568391551532170013818730901760364326520247165170786957) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((58508298665838491347491068698340004846813372116720020906063339201838576168895853782608882622199726454707809625043100368378712452721 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (145692619428773567417290372750139268936555917300165197584124220002800183295703146980685568391551532170013818730901760364326520247165170786957 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (229879626986226924929939600482979365905951561174754864063020603929540297485993060521648231043741452163911311661848263282723278104659199475230382173513812467 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G013082E0AtanDown * q11EdgeS003G013082E0AtanH0) - ((q11EdgeS003G013082E0AtanDown * q11EdgeS003G013082E0AtanP6) / (13 : Rat))) = N3.frac (229879626986226924929939600482979365905951561174754864063020603929540297485993060521648231043741452163911311661848263282723278104659199475230382173513812467) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((58508298665838491347491068698340004846813372116720020906063339201838576168895853782608882622199726454707809625043100368378712452721 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (145692619428773567417290372750139268936555917300165197584124220002800183295703146980685568391551532170013818730901760364326520247165170786957 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (229879626986339108246899756129890679492969168411836012119341731131680073135395216662785922466916580051572806341619173923146072460139730895820699355019769357 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G013082E0AtanDown * q11EdgeS003G013082E0AtanH0) + ((q11EdgeS003G013082E0AtanDown * q11EdgeS003G013082E0AtanP6) / (13 : Rat))) = N3.frac (229879626986339108246899756129890679492969168411836012119341731131680073135395216662785922466916580051572806341619173923146072460139730895820699355019769357) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((121013238715 : Int) * 549755813888 - (60506619357 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G013082E0AtanUp - q11EdgeS003G013082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((229879626986339108246899756129890679492969168411836012119341731131680073135395216662785922466916580051572806341619173923146072460139730895820699355019769357 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (229879626988246377716422649332779460515322048948978557737510454350680327112803051813273340304892914529823877791284082833090242400031297926860108274448233997 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G013082E0AtanDown * q11EdgeS003G013082E0AtanH0) + ((q11EdgeS003G013082E0AtanDown * q11EdgeS003G013082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G013082E0AtanUp - q11EdgeS003G013082E0AtanDown)) = N3.frac (229879626988246377716422649332779460515322048948978557737510454350680327112803051813273340304892914529823877791284082833090242400031297926860108274448233997) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G013082E0AtanSeries.lo = N3.frac (229879626986226924929939600482979365905951561174754864063020603929540297485993060521648231043741452163911311661848263282723278104659199475230382173513812467) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dfd04ea0a234719f
  have hBridge52 : q11EdgeS003G013082E0AtanSeries.hi = N3.frac (229879626988246377716422649332779460515322048948978557737510454350680327112803051813273340304892914529823877791284082833090242400031297926860108274448233997) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2eaa5f13a561ffba
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (229879626986226924929939600482979365905951561174754864063020603929540297485993060521648231043741452163911311661848263282723278104659199475230382173513812467 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (229879626986226924929939600482979365905951561174754864063020603929540297485993060521648231043741452163911311661848263282723278104659199475230382173513812467 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G013082E0AtanDown * q11EdgeS003G013082E0AtanH0) - ((q11EdgeS003G013082E0AtanDown * q11EdgeS003G013082E0AtanP6) / (13 : Rat))) = q11EdgeS003G013082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (229879626988246377716422649332779460515322048948978557737510454350680327112803051813273340304892914529823877791284082833090242400031297926860108274448233997 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (229879626988246377716422649332779460515322048948978557737510454350680327112803051813273340304892914529823877791284082833090242400031297926860108274448233997 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G013082E0AtanDown * q11EdgeS003G013082E0AtanH0) + ((q11EdgeS003G013082E0AtanDown * q11EdgeS003G013082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G013082E0AtanUp - q11EdgeS003G013082E0AtanDown)) = q11EdgeS003G013082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f98ebbaf17235688 : q11EdgeS003G013082E0AtanShifted.lo = N3.frac (229879626986226924929939600482979365905951561174754864063020603929540297485993060521648231043741452163911311661848263282723278104659199475230382173513812467) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G013082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e0d75cd89d7f9a53 : q11EdgeS003G013082E0AtanShifted.hi = N3.frac (229879626988246377716422649332779460515322048948978557737510454350680327112803051813273340304892914529823877791284082833090242400031297926860108274448233997) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G013082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082E0AtanShifted_exact : atanS q11EdgeS003G013082E0AtanReduced = q11EdgeS003G013082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G013082E0AtanReduced q11EdgeS003G013082E0AtanRatio q11EdgeS003G013082E0AtanIndex q11EdgeS003G013082E0AtanSeries q11EdgeS003G013082E0AtanShifted
    q11EdgeS003G013082E0AtanIndex_exact q11EdgeS003G013082E0AtanRatio_exact q11EdgeS003G013082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082E0AtanSeries.lo = N3.frac (229879626986226924929939600482979365905951561174754864063020603929540297485993060521648231043741452163911311661848263282723278104659199475230382173513812467) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dfd04ea0a234719f
  have hBridge5 : q11EdgeS003G013082E0AtanSeries.hi = N3.frac (229879626988246377716422649332779460515322048948978557737510454350680327112803051813273340304892914529823877791284082833090242400031297926860108274448233997) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2eaa5f13a561ffba
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (229879626986226924929939600482979365905951561174754864063020603929540297485993060521648231043741452163911311661848263282723278104659199475230382173513812467 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (229879626986226924929939600482979365905951561174754864063020603929540297485993060521648231043741452163911311661848263282723278104659199475230382173513812467 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G013082E0AtanSeries.lo) = N3.frac (229879626986226924929939600482979365905951561174754864063020603929540297485993060521648231043741452163911311661848263282723278104659199475230382173513812467) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (229879626988246377716422649332779460515322048948978557737510454350680327112803051813273340304892914529823877791284082833090242400031297926860108274448233997 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (229879626988246377716422649332779460515322048948978557737510454350680327112803051813273340304892914529823877791284082833090242400031297926860108274448233997 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G013082E0AtanSeries.hi) = N3.frac (229879626988246377716422649332779460515322048948978557737510454350680327112803051813273340304892914529823877791284082833090242400031297926860108274448233997) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G013082E0AtanShifted.lo = N3.frac (229879626986226924929939600482979365905951561174754864063020603929540297485993060521648231043741452163911311661848263282723278104659199475230382173513812467) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f98ebbaf17235688
  have hBridge17 : q11EdgeS003G013082E0AtanShifted.hi = N3.frac (229879626988246377716422649332779460515322048948978557737510454350680327112803051813273340304892914529823877791284082833090242400031297926860108274448233997) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e0d75cd89d7f9a53
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (229879626986226924929939600482979365905951561174754864063020603929540297485993060521648231043741452163911311661848263282723278104659199475230382173513812467 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (229879626986226924929939600482979365905951561174754864063020603929540297485993060521648231043741452163911311661848263282723278104659199475230382173513812467 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G013082E0AtanSeries.lo) = q11EdgeS003G013082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (229879626988246377716422649332779460515322048948978557737510454350680327112803051813273340304892914529823877791284082833090242400031297926860108274448233997 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (229879626988246377716422649332779460515322048948978557737510454350680327112803051813273340304892914529823877791284082833090242400031297926860108274448233997 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G013082E0AtanSeries.hi) = q11EdgeS003G013082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G013082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_610e116f71c891fe : q11EdgeS003G013082E0AtanPositive.lo = N3.frac (58444639353296955258936555649805481974775050611055287201052278495332563216614597424442620913848494591468241876296351147433982879189757030867156672292482635774952988639719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G013082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1d5953a3e9500eec : q11EdgeS003G013082E0AtanPositive.hi = N3.frac (58444639353335473264249825715971654312257440767059274690349576892835942556986356270762022560229775793786712962591939750387944910019558568783081713817411713324475807006233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G013082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082E0AtanPositive_exact : atanP q11EdgeS003G013082E0AtanMagnitude = q11EdgeS003G013082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G013082E0AtanMagnitude q11EdgeS003G013082E0AtanReduced q11EdgeS003G013082E0AtanShifted q11EdgeS003G013082E0AtanPositive
    q11EdgeS003G013082E0AtanReduced_exact q11EdgeS003G013082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082E0AtanMagnitude = N3.frac (3005492814552340495489) (330787242475000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (330787242475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 330787242474999999999 rfl
  have hInt7 : (1 : Int) * 330787242475000000000 < (3005492814552340495489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2674705572077340495488 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G013082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G013082E0AtanShifted.lo = N3.frac (229879626986226924929939600482979365905951561174754864063020603929540297485993060521648231043741452163911311661848263282723278104659199475230382173513812467) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f98ebbaf17235688
  have hBridge24 : q11EdgeS003G013082E0AtanShifted.hi = N3.frac (229879626988246377716422649332779460515322048948978557737510454350680327112803051813273340304892914529823877791284082833090242400031297926860108274448233997) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e0d75cd89d7f9a53
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (229879626988246377716422649332779460515322048948978557737510454350680327112803051813273340304892914529823877791284082833090242400031297926860108274448233997 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (58444639353296955258936555649805481974775050611055287201052278495332563216614597424442620913848494591468241876296351147433982879189757030867156672292482635774952988639719 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G013082E0AtanShifted.hi) = N3.frac (58444639353296955258936555649805481974775050611055287201052278495332563216614597424442620913848494591468241876296351147433982879189757030867156672292482635774952988639719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (229879626986226924929939600482979365905951561174754864063020603929540297485993060521648231043741452163911311661848263282723278104659199475230382173513812467 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (58444639353335473264249825715971654312257440767059274690349576892835942556986356270762022560229775793786712962591939750387944910019558568783081713817411713324475807006233 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G013082E0AtanShifted.lo) = N3.frac (58444639353335473264249825715971654312257440767059274690349576892835942556986356270762022560229775793786712962591939750387944910019558568783081713817411713324475807006233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G013082E0AtanPositive.lo = N3.frac (58444639353296955258936555649805481974775050611055287201052278495332563216614597424442620913848494591468241876296351147433982879189757030867156672292482635774952988639719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_610e116f71c891fe
  have hBridge46 : q11EdgeS003G013082E0AtanPositive.hi = N3.frac (58444639353335473264249825715971654312257440767059274690349576892835942556986356270762022560229775793786712962591939750387944910019558568783081713817411713324475807006233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1d5953a3e9500eec
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (58444639353296955258936555649805481974775050611055287201052278495332563216614597424442620913848494591468241876296351147433982879189757030867156672292482635774952988639719 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (58444639353296955258936555649805481974775050611055287201052278495332563216614597424442620913848494591468241876296351147433982879189757030867156672292482635774952988639719 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G013082E0AtanShifted.hi) = q11EdgeS003G013082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (58444639353335473264249825715971654312257440767059274690349576892835942556986356270762022560229775793786712962591939750387944910019558568783081713817411713324475807006233 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (58444639353335473264249825715971654312257440767059274690349576892835942556986356270762022560229775793786712962591939750387944910019558568783081713817411713324475807006233 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G013082E0AtanShifted.lo) = q11EdgeS003G013082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G013082E0AtanValue_exact : atanI q11EdgeS003G013082E0AtanArgument = q11EdgeS003G013082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G013082E0AtanArgument q11EdgeS003G013082E0AtanMagnitude q11EdgeS003G013082E0AtanPositive q11EdgeS003G013082E0AtanValue
    q11EdgeS003G013082E0AtanMagnitude_exact q11EdgeS003G013082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082E0AtanArgument = N3.frac (3005492814552340495489) (330787242475000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (330787242475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 330787242474999999999 rfl
  have hInt7 : (0 : Int) * 330787242475000000000 ≤ (3005492814552340495489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3005492814552340495489 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G013082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G013082E0AtanPositive.lo = N3.frac (58444639353296955258936555649805481974775050611055287201052278495332563216614597424442620913848494591468241876296351147433982879189757030867156672292482635774952988639719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_610e116f71c891fe
  have hBridge10 : q11EdgeS003G013082E0AtanPositive.hi = N3.frac (58444639353335473264249825715971654312257440767059274690349576892835942556986356270762022560229775793786712962591939750387944910019558568783081713817411713324475807006233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1d5953a3e9500eec
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1606580693861 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (58444639353296955258936555649805481974775050611055287201052278495332563216614597424442620913848494591468241876296351147433982879189757030867156672292482635774952988639719 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3025212192313559709738896291483656662137946906615192317844806660517851779445265834047855506671108410581822700663660799928620479582439581879654406272691749133473697234944 rfl
  have hInt13 : (58444639353296955258936555649805481974775050611055287201052278495332563216614597424442620913848494591468241876296351147433982879189757030867156672292482635774952988639719 : Int) * 1099511627776 < ((1606580693861 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 36973127633175185552507232694410224580157691375722550043883399631770111235704627103429602530660801517494807802408697977906175343201145360092780360780108250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS003G013082E0AtanPositive.lo) = N3.frac (1606580693861) 1099511627776 := root129_rdn_cert (1606580693861 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1606580693863 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (58444639353335473264249825715971654312257440767059274690349576892835942556986356270762022560229775793786712962591939750387944910019558568783081713817411713324475807006233 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5377867087503001711356137798195393582905172528289389394253513361191610861068503519587232166911727726958782919535856528267609621765779679782382978649863023354471207927807 rfl
  have hInt17 : (58444639353335473264249825715971654312257440767059274690349576892835942556986356270762022560229775793786712962591939750387944910019558568783081713817411713324475807006233 : Int) * 1099511627776 ≤ (1606580693863 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 34620472737985743550889991187698487659390465754048352967474692931096352154081389417890225870420182201117847583536502249567186201017805262190051788402936976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS003G013082E0AtanPositive.hi) = N3.frac (1606580693863) 1099511627776 := root129_rup_cert (1606580693863 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G013082E0AtanValue.lo = N3.frac (1606580693861) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G013082E0AtanValue.hi = N3.frac (1606580693863) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1606580693861 : Int) * 1099511627776 = (1606580693861 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G013082E0AtanPositive.lo) = q11EdgeS003G013082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1606580693863 : Int) * 1099511627776 = (1606580693863 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G013082E0AtanPositive.hi) = q11EdgeS003G013082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G013082E0 : EV := ⟨⟨((40268795267 : Rat) / 549755813888), ((80537590995 : Rat) / 1099511627776)⟩, ⟨((956633212429 : Rat) / 1099511627776), ((956633212623 : Rat) / 1099511627776)⟩, ⟨((1606580693861 : Rat) / 1099511627776), ((1606580693863 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G013082E0AtU_exact : edge q11EdgeS003G013082E0U q11EdgeS003G013082Y = q11EdgeS003G013082E0 := by
  refine q11Edge082_exact q11EdgeS003G013082E0U q11EdgeS003G013082Y q11EdgeS003G013082E0LogArgument q11EdgeS003G013082E0AtanArgument q11EdgeS003G013082E0LogValue q11EdgeS003G013082E0AtanValue q11EdgeS003G013082E0
    q11EdgeS003G013082E0LogArgument_exact q11EdgeS003G013082E0AtanArgument_exact q11EdgeS003G013082E0LogValue_exact q11EdgeS003G013082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082E0U = N3.frac (3005492814552340495489) (1266692313233418805000) := rfl
  have hBridge5 : q11EdgeS003G013082Y = N3.frac (66157448495000000) (253338462646683761) := rfl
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
  have hInt17 : 0 < (1266692313233418805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1266692313233418804999 rfl
  have hInt18 : (0 : Int) * 1266692313233418805000 ≤ (3005492814552340495489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3005492814552340495489 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G013082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (253338462646683761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 253338462646683760 rfl
  have hInt22 : (0 : Int) * 253338462646683761 ≤ (66157448495000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66157448495000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G013082E0LogValue.lo = N3.frac (956633212429) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G013082E0LogValue.hi = N3.frac (956633212623) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (956633212429 : Int) * (1099511627776 : Int) = (956633212429 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082E0LogValue.lo) = N3.frac (956633212429) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (956633212623 : Int) * (1099511627776 : Int) = (956633212623 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082E0LogValue.hi) = N3.frac (956633212623) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G013082E0AtanValue.lo = N3.frac (1606580693861) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G013082E0AtanValue.hi = N3.frac (1606580693863) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((956633212429 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-142878415347 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082E0LogValue.lo) - (1 : Rat)) = N3.frac (-142878415347) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1392742927214623176127078727680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3005492814552340495489 : Int) * (-142878415347 : Int) * (1392742927214623176127078727680000 : Int) = (-429420050680033351185445121869683 : Int) * 1266692313233418805000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G013082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082E0LogValue.lo) - (1 : Rat))) = N3.frac (-429420050680033351185445121869683) (1392742927214623176127078727680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (253338462646683761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4352321647545697425397121024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (66157448495000000 : Int) * (1606580693861 : Int) * (4352321647545697425397121024 : Int) = (1660738742299538596706171875 : Int) * 253338462646683761 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G013082Y * q11EdgeS003G013082E0AtanValue.lo) = N3.frac (1660738742299538596706171875) (4352321647545697425397121024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1392742927214623176127078727680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4352321647545697425397121024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1392742927214623176127078727680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-429420050680033351185445121869683 : Int) * 4352321647545697425397121024 + (1660738742299538596706171875 : Int) * 1392742927214623176127078727680000) * (1392742927214623176127078727680000 : Int) = (102016346855818999760529878130317 : Int) * 1392742927214623176127078727680000 * 4352321647545697425397121024 := rfl
  have hBridge57 : ((q11EdgeS003G013082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082E0AtanValue.lo)) = N3.frac (102016346855818999760529878130317) (1392742927214623176127078727680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((956633212623 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-142878415153 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082E0LogValue.hi) - (1 : Rat)) = N3.frac (-142878415153) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1392742927214623176127078727680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3005492814552340495489 : Int) * (-142878415153 : Int) * (1392742927214623176127078727680000 : Int) = (-429420050096967745162291065744817 : Int) * 1266692313233418805000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G013082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082E0LogValue.hi) - (1 : Rat))) = N3.frac (-429420050096967745162291065744817) (1392742927214623176127078727680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (253338462646683761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4352321647545697425397121024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (66157448495000000 : Int) * (1606580693863 : Int) * (4352321647545697425397121024 : Int) = (1660738742301606016971640625 : Int) * 253338462646683761 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G013082Y * q11EdgeS003G013082E0AtanValue.hi) = N3.frac (1660738742301606016971640625) (4352321647545697425397121024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1392742927214623176127078727680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4352321647545697425397121024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1392742927214623176127078727680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-429420050096967745162291065744817 : Int) * 4352321647545697425397121024 + (1660738742301606016971640625 : Int) * 1392742927214623176127078727680000) * (1392742927214623176127078727680000 : Int) = (102016347439546180268633934255183 : Int) * 1392742927214623176127078727680000 * 4352321647545697425397121024 := rfl
  have hBridge77 : ((q11EdgeS003G013082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082E0AtanValue.hi)) = N3.frac (102016347439546180268633934255183) (1392742927214623176127078727680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1392742927214623176127078727680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (80537590534 : Int) * 1392742927214623176127078727680000 ≤ (102016346855818999760529878130317 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66681508299129979874216343764992 rfl
  have hInt80 : (102016346855818999760529878130317 : Int) * 1099511627776 < ((80537590534 : Int)+1) * 1392742927214623176127078727680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1326061418915493196252862383915007 rfl
  have hBridge81 : (rdn ((q11EdgeS003G013082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082E0AtanValue.lo))) = N3.frac (80537590534) 1099511627776 := root129_rdn_cert (80537590534 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1392742927214623176127078727680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((80537590995 : Int)-1) * 1392742927214623176127078727680000 < (102016347439546180268633934255183 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1219757407132938470857479980843007 rfl
  have hInt84 : (102016347439546180268633934255183 : Int) * 1099511627776 ≤ (80537590995 : Int) * 1392742927214623176127078727680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 172985520081684705269598746836992 rfl
  have hBridge85 : (rup ((q11EdgeS003G013082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082E0AtanValue.hi))) = N3.frac (80537590995) 1099511627776 := root129_rup_cert (80537590995 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G013082E0.g.lo = N3.frac (40268795267) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (80537590534 : Int) * 549755813888 = (40268795267 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G013082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082E0AtanValue.lo))) = q11EdgeS003G013082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G013082E0.g.hi = N3.frac (80537590995) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (80537590995 : Int) * 1099511627776 = (80537590995 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G013082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082E0AtanValue.hi))) = q11EdgeS003G013082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G013082E0.l.lo = N3.frac (956633212429) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (956633212429 : Int) * 1099511627776 = (956633212429 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082E0LogValue.lo) = q11EdgeS003G013082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G013082E0.l.hi = N3.frac (956633212623) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (956633212623 : Int) * 1099511627776 = (956633212623 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082E0LogValue.hi) = q11EdgeS003G013082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G013082E0.a.lo = N3.frac (1606580693861) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1606580693861 : Int) * 1099511627776 = (1606580693861 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G013082E0AtanValue.lo = q11EdgeS003G013082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G013082E0.a.hi = N3.frac (1606580693863) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1606580693863 : Int) * 1099511627776 = (1606580693863 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G013082E0AtanValue.hi = q11EdgeS003G013082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G013082E0_exact : edge (q11EdgeS003G013082X) q11EdgeS003G013082Y = q11EdgeS003G013082E0 := by
  rw [q11EdgeS003G013082E0U_exact]
  exact q11EdgeS003G013082E0AtU_exact

end Li2Lean.P0.Q11Data
end
