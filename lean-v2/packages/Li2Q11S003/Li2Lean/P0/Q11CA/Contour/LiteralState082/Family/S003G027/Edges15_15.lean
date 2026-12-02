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
def q11EdgeS003G027082E2U : Rat := ((42999671074898729 : Rat) / 128627722502605000)
def q11EdgeS003G027082E2LogArgument : Rat := ((4226989159538342478746137605815441 : Rat) / 16545090996207156684231786025000000)
def q11EdgeS003G027082E2AtanArgument : Rat := ((338580087203927 : Rat) / 383975750000000)
theorem q11EdgeS003G027082E2U_exact : q11EdgeS003G027082X - 2 = q11EdgeS003G027082E2U := by
  have hBridge1 : q11EdgeS003G027082X = N3.frac (300255116080108729) (128627722502605000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((300255116080108729 : Int) * 1 - (2 : Int) * 128627722502605000) * (128627722502605000 : Int) = (42999671074898729 : Int) * 128627722502605000 * 1 := rfl
  have hBridge7 : (q11EdgeS003G027082X - (2 : Rat)) = N3.frac (42999671074898729) (128627722502605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G027082E2U = N3.frac (42999671074898729) (128627722502605000) := rfl
  have hInt9 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (42999671074898729 : Int) * 128627722502605000 = (42999671074898729 : Int) * 128627722502605000 := rfl
  have hBridge12 : (q11EdgeS003G027082X - (2 : Rat)) = q11EdgeS003G027082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G027082E2LogArgument_exact : q11EdgeS003G027082E2U ^ 2 + q11EdgeS003G027082Y ^ 2 = q11EdgeS003G027082E2LogArgument := by
  have hBridge1 : q11EdgeS003G027082E2U = N3.frac (42999671074898729) (128627722502605000) := rfl
  have hInt2 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (16545090996207156684231786025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (42999671074898729 : Int) * (42999671074898729 : Int) * (16545090996207156684231786025000000 : Int) = (1848971712549482416246137605815441 : Int) * 128627722502605000 * 128627722502605000 := rfl
  have hBridge6 : (q11EdgeS003G027082E2U * q11EdgeS003G027082E2U) = N3.frac (1848971712549482416246137605815441) (16545090996207156684231786025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082E2U ^ 2) = (q11EdgeS003G027082E2U * q11EdgeS003G027082E2U) := pow_two q11EdgeS003G027082E2U
  have hBridge8 : (q11EdgeS003G027082E2U ^ 2) = N3.frac (1848971712549482416246137605815441) (16545090996207156684231786025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082Y = N3.frac (9752984050000) (25725544500521) := rfl
  have hInt10 : (25725544500521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (25725544500521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (661803639848286267369271441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9752984050000 : Int) * (9752984050000 : Int) * (661803639848286267369271441 : Int) = (95120697879554402500000000 : Int) * 25725544500521 * 25725544500521 := rfl
  have hBridge14 : (q11EdgeS003G027082Y * q11EdgeS003G027082Y) = N3.frac (95120697879554402500000000) (661803639848286267369271441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G027082Y ^ 2) = (q11EdgeS003G027082Y * q11EdgeS003G027082Y) := pow_two q11EdgeS003G027082Y
  have hBridge16 : (q11EdgeS003G027082Y ^ 2) = N3.frac (95120697879554402500000000) (661803639848286267369271441) := hBridge15.trans hBridge14
  have hInt17 : (16545090996207156684231786025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (661803639848286267369271441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (16545090996207156684231786025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1848971712549482416246137605815441 : Int) * 661803639848286267369271441 + (95120697879554402500000000 : Int) * 16545090996207156684231786025000000) * (16545090996207156684231786025000000 : Int) = (4226989159538342478746137605815441 : Int) * 16545090996207156684231786025000000 * 661803639848286267369271441 := rfl
  have hBridge21 : ((q11EdgeS003G027082E2U ^ 2) + (q11EdgeS003G027082Y ^ 2)) = N3.frac (4226989159538342478746137605815441) (16545090996207156684231786025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G027082E2LogArgument = N3.frac (4226989159538342478746137605815441) (16545090996207156684231786025000000) := rfl
  have hInt23 : (16545090996207156684231786025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (16545090996207156684231786025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4226989159538342478746137605815441 : Int) * 16545090996207156684231786025000000 = (4226989159538342478746137605815441 : Int) * 16545090996207156684231786025000000 := rfl
  have hBridge26 : ((q11EdgeS003G027082E2U ^ 2) + (q11EdgeS003G027082Y ^ 2)) = q11EdgeS003G027082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G027082E2AtanArgument_exact : q11EdgeS003G027082E2U / q11EdgeS003G027082Y = q11EdgeS003G027082E2AtanArgument := by
  have hBridge1 : q11EdgeS003G027082E2U = N3.frac (42999671074898729) (128627722502605000) := rfl
  have hBridge2 : q11EdgeS003G027082Y = N3.frac (9752984050000) (25725544500521) := rfl
  have hInt3 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25725544500521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (383975750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (9752984050000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (42999671074898729 : Int) * 25725544500521 * (383975750000000 : Int) = (338580087203927 : Int) * 128627722502605000 * (9752984050000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G027082E2U / q11EdgeS003G027082Y) = N3.frac (338580087203927) (383975750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G027082E2AtanArgument = N3.frac (338580087203927) (383975750000000) := rfl
  have hInt10 : (383975750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (383975750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (338580087203927 : Int) * 383975750000000 = (338580087203927 : Int) * 383975750000000 := rfl
  have hBridge13 : (q11EdgeS003G027082E2U / q11EdgeS003G027082Y) = q11EdgeS003G027082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G027082E2LogK : Int := -2
def q11EdgeS003G027082E2LogDown : Rat := ((1123626030817 : Rat) / 1099511627776)
def q11EdgeS003G027082E2LogUp : Rat := ((561813015409 : Rat) / 549755813888)
def q11EdgeS003G027082E2LogY : Rat := ((24114403041 : Rat) / 2223137658593)
theorem q11EdgeS003G027082E2LogK_exact : logRed q11EdgeS003G027082E2LogArgument = q11EdgeS003G027082E2LogK := by
  have hBridge1 : q11EdgeS003G027082E2LogArgument = N3.frac (4226989159538342478746137605815441) (16545090996207156684231786025000000) := rfl
  have hInt2 : (16545090996207156684231786025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-3848609007719000433597582711045839 : Int) * 4226989159538342478746137605815441 + (983254099881297758018370116886701 : Int) * 16545090996207156684231786025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G027082E2LogArgument.num = (4226989159538342478746137605815441 : Int) ∧ q11EdgeS003G027082E2LogArgument.den = (16545090996207156684231786025000000 : Nat) := N3.canonical hInt2 (-3848609007719000433597582711045839) (983254099881297758018370116886701) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 111 ≤ 4226989159538342478746137605815441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4226989159538342478746137605815441 : Nat) < 2 ^ (111 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4226989159538342478746137605815441 = 111 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 113 ≤ 16545090996207156684231786025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (16545090996207156684231786025000000 : Nat) < 2 ^ (113 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 16545090996207156684231786025000000 = 113 := N3.log2 hInt8 hInt9
  have hInt11 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt12 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge13 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge13]
  have hBridge16 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge15
  have hBridge17 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge16.trans hBridge14
  have hInt18 : (16545090996207156684231786025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4136272749051789171057946506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4226989159538342478746137605815441 : Int) * 4 * (4136272749051789171057946506250000 : Int) = (4226989159538342478746137605815441 : Int) * 16545090996207156684231786025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS003G027082E2LogArgument / pow2z (-2 : Int)) = N3.frac (4226989159538342478746137605815441) (4136272749051789171057946506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (4136272749051789171057946506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4136272749051789171057946506249999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (4226989159538342478746137605815441 : Int) * 3 ≤ (4 : Int) * 4136272749051789171057946506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3864123517592129247993373207553677 rfl
  have hBridge43 : (q11EdgeS003G027082E2LogArgument / pow2z (-2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : 0 < (4136272749051789171057946506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4136272749051789171057946506249999 rfl
  have hInt46 : (2 : Int) * 4136272749051789171057946506250000 ≤ (4226989159538342478746137605815441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4408421980511449094122519804946323 rfl
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G027082E2LogArgument / pow2z (-2 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (111 : Int) - 113 = -2 := rfl
  have he : (Nat.log2 q11EdgeS003G027082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G027082E2LogArgument.den : Int) = -2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4226989159538342478746137605815441 : Int) - (Nat.log2 16545090996207156684231786025000000 : Int)) = -2
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS003G027082E2LogArgument (-2) he hBridge43 hBridge47
theorem q11EdgeS003G027082E2LogDown_exact : rdn (q11EdgeS003G027082E2LogArgument / pow2z q11EdgeS003G027082E2LogK) = q11EdgeS003G027082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS003G027082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS003G027082E2LogK]
  have hBridge9 : pow2z q11EdgeS003G027082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS003G027082E2LogArgument = N3.frac (4226989159538342478746137605815441) (16545090996207156684231786025000000) := rfl
  have hInt11 : (16545090996207156684231786025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4136272749051789171057946506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4226989159538342478746137605815441 : Int) * 4 * (4136272749051789171057946506250000 : Int) = (4226989159538342478746137605815441 : Int) * 16545090996207156684231786025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS003G027082E2LogArgument / pow2z q11EdgeS003G027082E2LogK) = N3.frac (4226989159538342478746137605815441) (4136272749051789171057946506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (4136272749051789171057946506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (1123626030817 : Int) * 4136272749051789171057946506250000 ≤ (4226989159538342478746137605815441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1926128842989356918622994639039216 rfl
  have hInt19 : (4226989159538342478746137605815441 : Int) * 1099511627776 < ((1123626030817 : Int)+1) * 4136272749051789171057946506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2210143906062432252434951867210783 rfl
  have hBridge20 : (rdn (q11EdgeS003G027082E2LogArgument / pow2z q11EdgeS003G027082E2LogK)) = N3.frac (1123626030817) 1099511627776 := root129_rdn_cert (1123626030817 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS003G027082E2LogDown = N3.frac (1123626030817) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1123626030817 : Int) * 1099511627776 = (1123626030817 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS003G027082E2LogArgument / pow2z q11EdgeS003G027082E2LogK)) = q11EdgeS003G027082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS003G027082E2LogUp_exact : rup (q11EdgeS003G027082E2LogArgument / pow2z q11EdgeS003G027082E2LogK) = q11EdgeS003G027082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := rfl
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS003G027082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS003G027082E2LogK]
  have hBridge16 : pow2z q11EdgeS003G027082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS003G027082E2LogArgument = N3.frac (4226989159538342478746137605815441) (16545090996207156684231786025000000) := rfl
  have hInt18 : (16545090996207156684231786025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4136272749051789171057946506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4226989159538342478746137605815441 : Int) * 4 * (4136272749051789171057946506250000 : Int) = (4226989159538342478746137605815441 : Int) * 16545090996207156684231786025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS003G027082E2LogArgument / pow2z q11EdgeS003G027082E2LogK) = N3.frac (4226989159538342478746137605815441) (4136272749051789171057946506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (4136272749051789171057946506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((1123626030818 : Int)-1) * 4136272749051789171057946506250000 < (4226989159538342478746137605815441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1926128842989356918622994639039215 rfl
  have hInt26 : (4226989159538342478746137605815441 : Int) * 1099511627776 ≤ (1123626030818 : Int) * 4136272749051789171057946506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2210143906062432252434951867210784 rfl
  have hBridge27 : (rup (q11EdgeS003G027082E2LogArgument / pow2z q11EdgeS003G027082E2LogK)) = N3.frac (1123626030818) 1099511627776 := root129_rup_cert (1123626030818 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS003G027082E2LogUp = N3.frac (561813015409) (549755813888) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1123626030818 : Int) * 549755813888 = (561813015409 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS003G027082E2LogArgument / pow2z q11EdgeS003G027082E2LogK)) = q11EdgeS003G027082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS003G027082E2LogY_exact : logCoordinate q11EdgeS003G027082E2LogDown = q11EdgeS003G027082E2LogY := by
  have hBridge1 : q11EdgeS003G027082E2LogDown = N3.frac (1123626030817) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1123626030817 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (24114403041 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G027082E2LogDown - (1 : Rat)) = N3.frac (24114403041) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1123626030817 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2223137658593 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G027082E2LogDown + (1 : Rat)) = N3.frac (2223137658593) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2223137658593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2223137658593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24114403041 : Int) * 1099511627776 * (2223137658593 : Int) = (24114403041 : Int) * 1099511627776 * (2223137658593 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G027082E2LogDown - (1 : Rat)) / (q11EdgeS003G027082E2LogDown + (1 : Rat))) = N3.frac (24114403041) (2223137658593) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G027082E2LogDown = ((q11EdgeS003G027082E2LogDown - (1 : Rat)) / (q11EdgeS003G027082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G027082E2LogDown = N3.frac (24114403041) (2223137658593) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G027082E2LogY = N3.frac (24114403041) (2223137658593) := rfl
  have hInt23 : (2223137658593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2223137658593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24114403041 : Int) * 2223137658593 = (24114403041 : Int) * 2223137658593 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G027082E2LogDown = q11EdgeS003G027082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G027082E2LogH0 : Rat := ((1135380202633210568678472972469149848486487699720264061692804981948316481697638212982366584550759341067922847507765118707595788 : Rat) / 1135335672498483977538003639667912930404527840199403093473835732063562821584507870384272631980035508024309107492806778514700865)
def q11EdgeS003G027082E2LogH1 : Rat := ((229732391299888311539691391603817770973864138669321464269334360284682089171694217290416074362397996449 : Rat) / 689148519636687971497806138034698560677701440958431093292027140651475594577968817786614141956872993155)
def q11EdgeS003G027082E2LogH2 : Rat := ((9296625964233665421750374104374444130047519745522354375655029236541953662048 : Rat) / 46479223293621480681500060762900477450544859954754793134623365588992275932865)
def q11EdgeS003G027082E2LogH3 : Rat := ((268718676472661702776165803178897778071909379053495 : Rat) / 1880858598477921621727797325905940187297105005526477)
def q11EdgeS003G027082E2LogH4 : Rat := ((54370985079504242604565268 : Rat) / 489291763856382256447225251)
def q11EdgeS003G027082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G027082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G027082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G027082E2LogP1 : Rat := ((581504434023790047681 : Rat) / 4942341049054366226739649)
def q11EdgeS003G027082E2LogP2 : Rat := ((338147406789328392423711801476664253477761 : Rat) / 24426735045167813269192173063713508925936428643201)
def q11EdgeS003G027082E2LogP3 : Rat := ((196634216401640707007205044874535193838750190691338204263122241 : Rat) / 120725255308107742029870287695845395975441194687674787362658092438940976449)
def q11EdgeS003G027082E2LogP4 : Rat := ((114343668718347533383495708208043147734391653829495135634598064058633189583321573121 : Rat) / 596665384966829412552213106523548537383291290873100513672750771126818696604302006741657265763526401)
def q11EdgeS003G027082E2LogP5 : Rat := ((66491350362266429146295732721669387027594010546751005921082313578815885859489283177593051260904517982401 : Rat) / 2948923824671386954644165297838734884167604779738709333698274628736526809310410052946162680467624696167036642838459164973249)
def q11EdgeS003G027082E2LogP6 : Rat := ((38665015059887267233410198225545620044583344104082978610686842735557107660096742819369472468908717937710111120023641708862081 : Rat) / 14574587269207796542990996896753693530029073489559088875890061278392877889580386229538455177777790582763143110947865193727640957891731422001572649601)
theorem q11EdgeS003G027082E2LogH6_exact : hsum (q11EdgeS003G027082E2LogY ^ 2) 6 0 = q11EdgeS003G027082E2LogH6 := by
  have hBridge1 : q11EdgeS003G027082E2LogY = N3.frac (24114403041) (2223137658593) := rfl
  have hInt2 : (2223137658593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2223137658593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4942341049054366226739649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24114403041 : Int) * (24114403041 : Int) * (4942341049054366226739649 : Int) = (581504434023790047681 : Int) * 2223137658593 * 2223137658593 := rfl
  have hBridge6 : (q11EdgeS003G027082E2LogY * q11EdgeS003G027082E2LogY) = N3.frac (581504434023790047681) (4942341049054366226739649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082E2LogY ^ 2) = (q11EdgeS003G027082E2LogY * q11EdgeS003G027082E2LogY) := pow_two q11EdgeS003G027082E2LogY
  have hBridge8 : (q11EdgeS003G027082E2LogY ^ 2) = N3.frac (581504434023790047681) (4942341049054366226739649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G027082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G027082E2LogH5_exact : hsum (q11EdgeS003G027082E2LogY ^ 2) 5 1 = q11EdgeS003G027082E2LogH5 := by
  have hBridge1 : q11EdgeS003G027082E2LogY = N3.frac (24114403041) (2223137658593) := rfl
  have hInt2 : (2223137658593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2223137658593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4942341049054366226739649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24114403041 : Int) * (24114403041 : Int) * (4942341049054366226739649 : Int) = (581504434023790047681 : Int) * 2223137658593 * 2223137658593 := rfl
  have hBridge6 : (q11EdgeS003G027082E2LogY * q11EdgeS003G027082E2LogY) = N3.frac (581504434023790047681) (4942341049054366226739649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082E2LogY ^ 2) = (q11EdgeS003G027082E2LogY * q11EdgeS003G027082E2LogY) := pow_two q11EdgeS003G027082E2LogY
  have hBridge8 : (q11EdgeS003G027082E2LogY ^ 2) = N3.frac (581504434023790047681) (4942341049054366226739649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4942341049054366226739649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (581504434023790047681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4942341049054366226739649 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G027082E2LogY ^ 2) * q11EdgeS003G027082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G027082E2LogY ^ 2) * q11EdgeS003G027082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G027082E2LogY ^ 2) * q11EdgeS003G027082E2LogH6)) = q11EdgeS003G027082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082E2LogY ^ 2) 5 0 q11EdgeS003G027082E2LogH6 q11EdgeS003G027082E2LogH5 q11EdgeS003G027082E2LogH6_exact hBridge32
theorem q11EdgeS003G027082E2LogH4_exact : hsum (q11EdgeS003G027082E2LogY ^ 2) 4 2 = q11EdgeS003G027082E2LogH4 := by
  have hBridge1 : q11EdgeS003G027082E2LogY = N3.frac (24114403041) (2223137658593) := rfl
  have hInt2 : (2223137658593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2223137658593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4942341049054366226739649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24114403041 : Int) * (24114403041 : Int) * (4942341049054366226739649 : Int) = (581504434023790047681 : Int) * 2223137658593 * 2223137658593 := rfl
  have hBridge6 : (q11EdgeS003G027082E2LogY * q11EdgeS003G027082E2LogY) = N3.frac (581504434023790047681) (4942341049054366226739649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082E2LogY ^ 2) = (q11EdgeS003G027082E2LogY * q11EdgeS003G027082E2LogY) := pow_two q11EdgeS003G027082E2LogY
  have hBridge8 : (q11EdgeS003G027082E2LogY ^ 2) = N3.frac (581504434023790047681) (4942341049054366226739649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082E2LogH4 = N3.frac (54370985079504242604565268) (489291763856382256447225251) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4942341049054366226739649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54365751539598028494136139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (581504434023790047681 : Int) * (1 : Int) * (54365751539598028494136139 : Int) = (581504434023790047681 : Int) * 4942341049054366226739649 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G027082E2LogY ^ 2) * q11EdgeS003G027082E2LogH5) = N3.frac (581504434023790047681) (54365751539598028494136139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54365751539598028494136139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (489291763856382256447225251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54365751539598028494136139 + (581504434023790047681 : Int) * 9) * (489291763856382256447225251 : Int) = (54370985079504242604565268 : Int) * 9 * 54365751539598028494136139 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G027082E2LogY ^ 2) * q11EdgeS003G027082E2LogH5)) = N3.frac (54370985079504242604565268) (489291763856382256447225251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (489291763856382256447225251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (489291763856382256447225251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54370985079504242604565268 : Int) * 489291763856382256447225251 = (54370985079504242604565268 : Int) * 489291763856382256447225251 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G027082E2LogY ^ 2) * q11EdgeS003G027082E2LogH5)) = q11EdgeS003G027082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082E2LogY ^ 2) 4 1 q11EdgeS003G027082E2LogH5 q11EdgeS003G027082E2LogH4 q11EdgeS003G027082E2LogH5_exact hBridge32
theorem q11EdgeS003G027082E2LogH3_exact : hsum (q11EdgeS003G027082E2LogY ^ 2) 3 3 = q11EdgeS003G027082E2LogH3 := by
  have hBridge1 : q11EdgeS003G027082E2LogY = N3.frac (24114403041) (2223137658593) := rfl
  have hInt2 : (2223137658593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2223137658593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4942341049054366226739649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24114403041 : Int) * (24114403041 : Int) * (4942341049054366226739649 : Int) = (581504434023790047681 : Int) * 2223137658593 * 2223137658593 := rfl
  have hBridge6 : (q11EdgeS003G027082E2LogY * q11EdgeS003G027082E2LogY) = N3.frac (581504434023790047681) (4942341049054366226739649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082E2LogY ^ 2) = (q11EdgeS003G027082E2LogY * q11EdgeS003G027082E2LogY) := pow_two q11EdgeS003G027082E2LogY
  have hBridge8 : (q11EdgeS003G027082E2LogY ^ 2) = N3.frac (581504434023790047681) (4942341049054366226739649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082E2LogH3 = N3.frac (268718676472661702776165803178897778071909379053495) (1880858598477921621727797325905940187297105005526477) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082E2LogH4 = N3.frac (54370985079504242604565268) (489291763856382256447225251) := rfl
  have hInt19 : (4942341049054366226739649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (489291763856382256447225251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (268694085496845945961113903700848598185300715075211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (581504434023790047681 : Int) * (54370985079504242604565268 : Int) * (268694085496845945961113903700848598185300715075211 : Int) = (3512996545108116435985639721311412372666282612 : Int) * 4942341049054366226739649 * 489291763856382256447225251 := rfl
  have hBridge23 : ((q11EdgeS003G027082E2LogY ^ 2) * q11EdgeS003G027082E2LogH4) = N3.frac (3512996545108116435985639721311412372666282612) (268694085496845945961113903700848598185300715075211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (268694085496845945961113903700848598185300715075211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1880858598477921621727797325905940187297105005526477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 268694085496845945961113903700848598185300715075211 + (3512996545108116435985639721311412372666282612 : Int) * 7) * (1880858598477921621727797325905940187297105005526477 : Int) = (268718676472661702776165803178897778071909379053495 : Int) * 7 * 268694085496845945961113903700848598185300715075211 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G027082E2LogY ^ 2) * q11EdgeS003G027082E2LogH4)) = N3.frac (268718676472661702776165803178897778071909379053495) (1880858598477921621727797325905940187297105005526477) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1880858598477921621727797325905940187297105005526477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1880858598477921621727797325905940187297105005526477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (268718676472661702776165803178897778071909379053495 : Int) * 1880858598477921621727797325905940187297105005526477 = (268718676472661702776165803178897778071909379053495 : Int) * 1880858598477921621727797325905940187297105005526477 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G027082E2LogY ^ 2) * q11EdgeS003G027082E2LogH4)) = q11EdgeS003G027082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082E2LogY ^ 2) 3 2 q11EdgeS003G027082E2LogH4 q11EdgeS003G027082E2LogH3 q11EdgeS003G027082E2LogH4_exact hBridge32
theorem q11EdgeS003G027082E2LogH2_exact : hsum (q11EdgeS003G027082E2LogY ^ 2) 2 4 = q11EdgeS003G027082E2LogH2 := by
  have hBridge1 : q11EdgeS003G027082E2LogY = N3.frac (24114403041) (2223137658593) := rfl
  have hInt2 : (2223137658593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2223137658593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4942341049054366226739649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24114403041 : Int) * (24114403041 : Int) * (4942341049054366226739649 : Int) = (581504434023790047681 : Int) * 2223137658593 * 2223137658593 := rfl
  have hBridge6 : (q11EdgeS003G027082E2LogY * q11EdgeS003G027082E2LogY) = N3.frac (581504434023790047681) (4942341049054366226739649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082E2LogY ^ 2) = (q11EdgeS003G027082E2LogY * q11EdgeS003G027082E2LogY) := pow_two q11EdgeS003G027082E2LogY
  have hBridge8 : (q11EdgeS003G027082E2LogY ^ 2) = N3.frac (581504434023790047681) (4942341049054366226739649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082E2LogH2 = N3.frac (9296625964233665421750374104374444130047519745522354375655029236541953662048) (46479223293621480681500060762900477450544859954754793134623365588992275932865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082E2LogH3 = N3.frac (268718676472661702776165803178897778071909379053495) (1880858598477921621727797325905940187297105005526477) := rfl
  have hInt19 : (4942341049054366226739649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1880858598477921621727797325905940187297105005526477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9295844658724296136300012152580095490108971990950958626924673117798455186573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (581504434023790047681 : Int) * (268718676472661702776165803178897778071909379053495 : Int) * (9295844658724296136300012152580095490108971990950958626924673117798455186573 : Int) = (156261101873857090072390358869727987709550914279149746071223748699695095 : Int) * 4942341049054366226739649 * 1880858598477921621727797325905940187297105005526477 := rfl
  have hBridge23 : ((q11EdgeS003G027082E2LogY ^ 2) * q11EdgeS003G027082E2LogH3) = N3.frac (156261101873857090072390358869727987709550914279149746071223748699695095) (9295844658724296136300012152580095490108971990950958626924673117798455186573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9295844658724296136300012152580095490108971990950958626924673117798455186573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (46479223293621480681500060762900477450544859954754793134623365588992275932865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9295844658724296136300012152580095490108971990950958626924673117798455186573 + (156261101873857090072390358869727987709550914279149746071223748699695095 : Int) * 5) * (46479223293621480681500060762900477450544859954754793134623365588992275932865 : Int) = (9296625964233665421750374104374444130047519745522354375655029236541953662048 : Int) * 5 * 9295844658724296136300012152580095490108971990950958626924673117798455186573 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G027082E2LogY ^ 2) * q11EdgeS003G027082E2LogH3)) = N3.frac (9296625964233665421750374104374444130047519745522354375655029236541953662048) (46479223293621480681500060762900477450544859954754793134623365588992275932865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (46479223293621480681500060762900477450544859954754793134623365588992275932865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (46479223293621480681500060762900477450544859954754793134623365588992275932865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9296625964233665421750374104374444130047519745522354375655029236541953662048 : Int) * 46479223293621480681500060762900477450544859954754793134623365588992275932865 = (9296625964233665421750374104374444130047519745522354375655029236541953662048 : Int) * 46479223293621480681500060762900477450544859954754793134623365588992275932865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G027082E2LogY ^ 2) * q11EdgeS003G027082E2LogH3)) = q11EdgeS003G027082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082E2LogY ^ 2) 2 3 q11EdgeS003G027082E2LogH3 q11EdgeS003G027082E2LogH2 q11EdgeS003G027082E2LogH3_exact hBridge32
theorem q11EdgeS003G027082E2LogH1_exact : hsum (q11EdgeS003G027082E2LogY ^ 2) 1 5 = q11EdgeS003G027082E2LogH1 := by
  have hBridge1 : q11EdgeS003G027082E2LogY = N3.frac (24114403041) (2223137658593) := rfl
  have hInt2 : (2223137658593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2223137658593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4942341049054366226739649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24114403041 : Int) * (24114403041 : Int) * (4942341049054366226739649 : Int) = (581504434023790047681 : Int) * 2223137658593 * 2223137658593 := rfl
  have hBridge6 : (q11EdgeS003G027082E2LogY * q11EdgeS003G027082E2LogY) = N3.frac (581504434023790047681) (4942341049054366226739649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082E2LogY ^ 2) = (q11EdgeS003G027082E2LogY * q11EdgeS003G027082E2LogY) := pow_two q11EdgeS003G027082E2LogY
  have hBridge8 : (q11EdgeS003G027082E2LogY ^ 2) = N3.frac (581504434023790047681) (4942341049054366226739649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082E2LogH1 = N3.frac (229732391299888311539691391603817770973864138669321464269334360284682089171694217290416074362397996449) (689148519636687971497806138034698560677701440958431093292027140651475594577968817786614141956872993155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082E2LogH2 = N3.frac (9296625964233665421750374104374444130047519745522354375655029236541953662048) (46479223293621480681500060762900477450544859954754793134623365588992275932865) := rfl
  have hInt19 : (4942341049054366226739649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (46479223293621480681500060762900477450544859954754793134623365588992275932865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (229716173212229323832602046011566186892567146986143697764009046883825198192656272595538047318957664385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (581504434023790047681 : Int) * (9296625964233665421750374104374444130047519745522354375655029236541953662048 : Int) * (229716173212229323832602046011566186892567146986143697764009046883825198192656272595538047318957664385 : Int) = (5406029219662569029781864083861360432330561059255501775104466952296993012648231626009014480110688 : Int) * 4942341049054366226739649 * 46479223293621480681500060762900477450544859954754793134623365588992275932865 := rfl
  have hBridge23 : ((q11EdgeS003G027082E2LogY ^ 2) * q11EdgeS003G027082E2LogH2) = N3.frac (5406029219662569029781864083861360432330561059255501775104466952296993012648231626009014480110688) (229716173212229323832602046011566186892567146986143697764009046883825198192656272595538047318957664385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (229716173212229323832602046011566186892567146986143697764009046883825198192656272595538047318957664385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (689148519636687971497806138034698560677701440958431093292027140651475594577968817786614141956872993155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 229716173212229323832602046011566186892567146986143697764009046883825198192656272595538047318957664385 + (5406029219662569029781864083861360432330561059255501775104466952296993012648231626009014480110688 : Int) * 3) * (689148519636687971497806138034698560677701440958431093292027140651475594577968817786614141956872993155 : Int) = (229732391299888311539691391603817770973864138669321464269334360284682089171694217290416074362397996449 : Int) * 3 * 229716173212229323832602046011566186892567146986143697764009046883825198192656272595538047318957664385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G027082E2LogY ^ 2) * q11EdgeS003G027082E2LogH2)) = N3.frac (229732391299888311539691391603817770973864138669321464269334360284682089171694217290416074362397996449) (689148519636687971497806138034698560677701440958431093292027140651475594577968817786614141956872993155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (689148519636687971497806138034698560677701440958431093292027140651475594577968817786614141956872993155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (689148519636687971497806138034698560677701440958431093292027140651475594577968817786614141956872993155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (229732391299888311539691391603817770973864138669321464269334360284682089171694217290416074362397996449 : Int) * 689148519636687971497806138034698560677701440958431093292027140651475594577968817786614141956872993155 = (229732391299888311539691391603817770973864138669321464269334360284682089171694217290416074362397996449 : Int) * 689148519636687971497806138034698560677701440958431093292027140651475594577968817786614141956872993155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G027082E2LogY ^ 2) * q11EdgeS003G027082E2LogH2)) = q11EdgeS003G027082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082E2LogY ^ 2) 1 4 q11EdgeS003G027082E2LogH2 q11EdgeS003G027082E2LogH1 q11EdgeS003G027082E2LogH2_exact hBridge32
theorem q11EdgeS003G027082E2LogH0_exact : hsum (q11EdgeS003G027082E2LogY ^ 2) 0 6 = q11EdgeS003G027082E2LogH0 := by
  have hBridge1 : q11EdgeS003G027082E2LogY = N3.frac (24114403041) (2223137658593) := rfl
  have hInt2 : (2223137658593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2223137658593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4942341049054366226739649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24114403041 : Int) * (24114403041 : Int) * (4942341049054366226739649 : Int) = (581504434023790047681 : Int) * 2223137658593 * 2223137658593 := rfl
  have hBridge6 : (q11EdgeS003G027082E2LogY * q11EdgeS003G027082E2LogY) = N3.frac (581504434023790047681) (4942341049054366226739649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082E2LogY ^ 2) = (q11EdgeS003G027082E2LogY * q11EdgeS003G027082E2LogY) := pow_two q11EdgeS003G027082E2LogY
  have hBridge8 : (q11EdgeS003G027082E2LogY ^ 2) = N3.frac (581504434023790047681) (4942341049054366226739649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G027082E2LogH0 = N3.frac (1135380202633210568678472972469149848486487699720264061692804981948316481697638212982366584550759341067922847507765118707595788) (1135335672498483977538003639667912930404527840199403093473835732063562821584507870384272631980035508024309107492806778514700865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G027082E2LogH1 = N3.frac (229732391299888311539691391603817770973864138669321464269334360284682089171694217290416074362397996449) (689148519636687971497806138034698560677701440958431093292027140651475594577968817786614141956872993155) := rfl
  have hInt19 : (4942341049054366226739649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (689148519636687971497806138034698560677701440958431093292027140651475594577968817786614141956872993155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1135335672498483977538003639667912930404527840199403093473835732063562821584507870384272631980035508024309107492806778514700865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (581504434023790047681 : Int) * (229732391299888311539691391603817770973864138669321464269334360284682089171694217290416074362397996449 : Int) * (1135335672498483977538003639667912930404527840199403093473835732063562821584507870384272631980035508024309107492806778514700865 : Int) = (44530134726591140469332801236918081959859520860968218969249884753660113130342598093952570723833043613740014958340192894923 : Int) * 4942341049054366226739649 * 689148519636687971497806138034698560677701440958431093292027140651475594577968817786614141956872993155 := rfl
  have hBridge23 : ((q11EdgeS003G027082E2LogY ^ 2) * q11EdgeS003G027082E2LogH1) = N3.frac (44530134726591140469332801236918081959859520860968218969249884753660113130342598093952570723833043613740014958340192894923) (1135335672498483977538003639667912930404527840199403093473835732063562821584507870384272631980035508024309107492806778514700865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1135335672498483977538003639667912930404527840199403093473835732063562821584507870384272631980035508024309107492806778514700865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1135335672498483977538003639667912930404527840199403093473835732063562821584507870384272631980035508024309107492806778514700865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1135335672498483977538003639667912930404527840199403093473835732063562821584507870384272631980035508024309107492806778514700865 + (44530134726591140469332801236918081959859520860968218969249884753660113130342598093952570723833043613740014958340192894923 : Int) * 1) * (1135335672498483977538003639667912930404527840199403093473835732063562821584507870384272631980035508024309107492806778514700865 : Int) = (1135380202633210568678472972469149848486487699720264061692804981948316481697638212982366584550759341067922847507765118707595788 : Int) * 1 * 1135335672498483977538003639667912930404527840199403093473835732063562821584507870384272631980035508024309107492806778514700865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G027082E2LogY ^ 2) * q11EdgeS003G027082E2LogH1)) = N3.frac (1135380202633210568678472972469149848486487699720264061692804981948316481697638212982366584550759341067922847507765118707595788) (1135335672498483977538003639667912930404527840199403093473835732063562821584507870384272631980035508024309107492806778514700865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1135335672498483977538003639667912930404527840199403093473835732063562821584507870384272631980035508024309107492806778514700865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1135335672498483977538003639667912930404527840199403093473835732063562821584507870384272631980035508024309107492806778514700865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1135380202633210568678472972469149848486487699720264061692804981948316481697638212982366584550759341067922847507765118707595788 : Int) * 1135335672498483977538003639667912930404527840199403093473835732063562821584507870384272631980035508024309107492806778514700865 = (1135380202633210568678472972469149848486487699720264061692804981948316481697638212982366584550759341067922847507765118707595788 : Int) * 1135335672498483977538003639667912930404527840199403093473835732063562821584507870384272631980035508024309107492806778514700865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G027082E2LogY ^ 2) * q11EdgeS003G027082E2LogH1)) = q11EdgeS003G027082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G027082E2LogY ^ 2) 0 5 q11EdgeS003G027082E2LogH1 q11EdgeS003G027082E2LogH0 q11EdgeS003G027082E2LogH1_exact hBridge32
theorem q11EdgeS003G027082E2LogP0_exact : (q11EdgeS003G027082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G027082E2LogP0 := by
  have hBridge1 : q11EdgeS003G027082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G027082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G027082E2LogP1_exact : (q11EdgeS003G027082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G027082E2LogP1 := by
  have hBridge1 : q11EdgeS003G027082E2LogP1 = N3.frac (581504434023790047681) (4942341049054366226739649) := rfl
  have hBridge2 : q11EdgeS003G027082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G027082E2LogY = N3.frac (24114403041) (2223137658593) := rfl
  have hInt4 : (2223137658593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2223137658593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4942341049054366226739649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24114403041 : Int) * (24114403041 : Int) * (4942341049054366226739649 : Int) = (581504434023790047681 : Int) * 2223137658593 * 2223137658593 := rfl
  have hBridge8 : (q11EdgeS003G027082E2LogY * q11EdgeS003G027082E2LogY) = N3.frac (581504434023790047681) (4942341049054366226739649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082E2LogY ^ 2) = (q11EdgeS003G027082E2LogY * q11EdgeS003G027082E2LogY) := pow_two q11EdgeS003G027082E2LogY
  have hBridge10 : (q11EdgeS003G027082E2LogY ^ 2) = N3.frac (581504434023790047681) (4942341049054366226739649) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4942341049054366226739649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4942341049054366226739649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (581504434023790047681 : Int) * (4942341049054366226739649 : Int) = (581504434023790047681 : Int) * 1 * 4942341049054366226739649 := rfl
  have hBridge15 : (q11EdgeS003G027082E2LogP0 * (q11EdgeS003G027082E2LogY ^ 2)) = N3.frac (581504434023790047681) (4942341049054366226739649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4942341049054366226739649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4942341049054366226739649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (581504434023790047681 : Int) * 4942341049054366226739649 = (581504434023790047681 : Int) * 4942341049054366226739649 := rfl
  have hBridge19 : (q11EdgeS003G027082E2LogP0 * (q11EdgeS003G027082E2LogY ^ 2)) = q11EdgeS003G027082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082E2LogY ^ 2) 0 q11EdgeS003G027082E2LogP0 q11EdgeS003G027082E2LogP1 q11EdgeS003G027082E2LogP0_exact hBridge19
theorem q11EdgeS003G027082E2LogP2_exact : (q11EdgeS003G027082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G027082E2LogP2 := by
  have hBridge1 : q11EdgeS003G027082E2LogP2 = N3.frac (338147406789328392423711801476664253477761) (24426735045167813269192173063713508925936428643201) := rfl
  have hBridge2 : q11EdgeS003G027082E2LogP1 = N3.frac (581504434023790047681) (4942341049054366226739649) := rfl
  have hBridge3 : q11EdgeS003G027082E2LogY = N3.frac (24114403041) (2223137658593) := rfl
  have hInt4 : (2223137658593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2223137658593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4942341049054366226739649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24114403041 : Int) * (24114403041 : Int) * (4942341049054366226739649 : Int) = (581504434023790047681 : Int) * 2223137658593 * 2223137658593 := rfl
  have hBridge8 : (q11EdgeS003G027082E2LogY * q11EdgeS003G027082E2LogY) = N3.frac (581504434023790047681) (4942341049054366226739649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082E2LogY ^ 2) = (q11EdgeS003G027082E2LogY * q11EdgeS003G027082E2LogY) := pow_two q11EdgeS003G027082E2LogY
  have hBridge10 : (q11EdgeS003G027082E2LogY ^ 2) = N3.frac (581504434023790047681) (4942341049054366226739649) := hBridge9.trans hBridge8
  have hInt11 : (4942341049054366226739649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4942341049054366226739649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24426735045167813269192173063713508925936428643201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (581504434023790047681 : Int) * (581504434023790047681 : Int) * (24426735045167813269192173063713508925936428643201 : Int) = (338147406789328392423711801476664253477761 : Int) * 4942341049054366226739649 * 4942341049054366226739649 := rfl
  have hBridge15 : (q11EdgeS003G027082E2LogP1 * (q11EdgeS003G027082E2LogY ^ 2)) = N3.frac (338147406789328392423711801476664253477761) (24426735045167813269192173063713508925936428643201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24426735045167813269192173063713508925936428643201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24426735045167813269192173063713508925936428643201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (338147406789328392423711801476664253477761 : Int) * 24426735045167813269192173063713508925936428643201 = (338147406789328392423711801476664253477761 : Int) * 24426735045167813269192173063713508925936428643201 := rfl
  have hBridge19 : (q11EdgeS003G027082E2LogP1 * (q11EdgeS003G027082E2LogY ^ 2)) = q11EdgeS003G027082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082E2LogY ^ 2) 1 q11EdgeS003G027082E2LogP1 q11EdgeS003G027082E2LogP2 q11EdgeS003G027082E2LogP1_exact hBridge19
theorem q11EdgeS003G027082E2LogP3_exact : (q11EdgeS003G027082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G027082E2LogP3 := by
  have hBridge1 : q11EdgeS003G027082E2LogP3 = N3.frac (196634216401640707007205044874535193838750190691338204263122241) (120725255308107742029870287695845395975441194687674787362658092438940976449) := rfl
  have hBridge2 : q11EdgeS003G027082E2LogP2 = N3.frac (338147406789328392423711801476664253477761) (24426735045167813269192173063713508925936428643201) := rfl
  have hBridge3 : q11EdgeS003G027082E2LogY = N3.frac (24114403041) (2223137658593) := rfl
  have hInt4 : (2223137658593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2223137658593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4942341049054366226739649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24114403041 : Int) * (24114403041 : Int) * (4942341049054366226739649 : Int) = (581504434023790047681 : Int) * 2223137658593 * 2223137658593 := rfl
  have hBridge8 : (q11EdgeS003G027082E2LogY * q11EdgeS003G027082E2LogY) = N3.frac (581504434023790047681) (4942341049054366226739649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082E2LogY ^ 2) = (q11EdgeS003G027082E2LogY * q11EdgeS003G027082E2LogY) := pow_two q11EdgeS003G027082E2LogY
  have hBridge10 : (q11EdgeS003G027082E2LogY ^ 2) = N3.frac (581504434023790047681) (4942341049054366226739649) := hBridge9.trans hBridge8
  have hInt11 : (24426735045167813269192173063713508925936428643201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4942341049054366226739649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (120725255308107742029870287695845395975441194687674787362658092438940976449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (338147406789328392423711801476664253477761 : Int) * (581504434023790047681 : Int) * (120725255308107742029870287695845395975441194687674787362658092438940976449 : Int) = (196634216401640707007205044874535193838750190691338204263122241 : Int) * 24426735045167813269192173063713508925936428643201 * 4942341049054366226739649 := rfl
  have hBridge15 : (q11EdgeS003G027082E2LogP2 * (q11EdgeS003G027082E2LogY ^ 2)) = N3.frac (196634216401640707007205044874535193838750190691338204263122241) (120725255308107742029870287695845395975441194687674787362658092438940976449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (120725255308107742029870287695845395975441194687674787362658092438940976449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (120725255308107742029870287695845395975441194687674787362658092438940976449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (196634216401640707007205044874535193838750190691338204263122241 : Int) * 120725255308107742029870287695845395975441194687674787362658092438940976449 = (196634216401640707007205044874535193838750190691338204263122241 : Int) * 120725255308107742029870287695845395975441194687674787362658092438940976449 := rfl
  have hBridge19 : (q11EdgeS003G027082E2LogP2 * (q11EdgeS003G027082E2LogY ^ 2)) = q11EdgeS003G027082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082E2LogY ^ 2) 2 q11EdgeS003G027082E2LogP2 q11EdgeS003G027082E2LogP3 q11EdgeS003G027082E2LogP2_exact hBridge19
theorem q11EdgeS003G027082E2LogP4_exact : (q11EdgeS003G027082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G027082E2LogP4 := by
  have hBridge1 : q11EdgeS003G027082E2LogP4 = N3.frac (114343668718347533383495708208043147734391653829495135634598064058633189583321573121) (596665384966829412552213106523548537383291290873100513672750771126818696604302006741657265763526401) := rfl
  have hBridge2 : q11EdgeS003G027082E2LogP3 = N3.frac (196634216401640707007205044874535193838750190691338204263122241) (120725255308107742029870287695845395975441194687674787362658092438940976449) := rfl
  have hBridge3 : q11EdgeS003G027082E2LogY = N3.frac (24114403041) (2223137658593) := rfl
  have hInt4 : (2223137658593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2223137658593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4942341049054366226739649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24114403041 : Int) * (24114403041 : Int) * (4942341049054366226739649 : Int) = (581504434023790047681 : Int) * 2223137658593 * 2223137658593 := rfl
  have hBridge8 : (q11EdgeS003G027082E2LogY * q11EdgeS003G027082E2LogY) = N3.frac (581504434023790047681) (4942341049054366226739649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082E2LogY ^ 2) = (q11EdgeS003G027082E2LogY * q11EdgeS003G027082E2LogY) := pow_two q11EdgeS003G027082E2LogY
  have hBridge10 : (q11EdgeS003G027082E2LogY ^ 2) = N3.frac (581504434023790047681) (4942341049054366226739649) := hBridge9.trans hBridge8
  have hInt11 : (120725255308107742029870287695845395975441194687674787362658092438940976449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4942341049054366226739649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (596665384966829412552213106523548537383291290873100513672750771126818696604302006741657265763526401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (196634216401640707007205044874535193838750190691338204263122241 : Int) * (581504434023790047681 : Int) * (596665384966829412552213106523548537383291290873100513672750771126818696604302006741657265763526401 : Int) = (114343668718347533383495708208043147734391653829495135634598064058633189583321573121 : Int) * 120725255308107742029870287695845395975441194687674787362658092438940976449 * 4942341049054366226739649 := rfl
  have hBridge15 : (q11EdgeS003G027082E2LogP3 * (q11EdgeS003G027082E2LogY ^ 2)) = N3.frac (114343668718347533383495708208043147734391653829495135634598064058633189583321573121) (596665384966829412552213106523548537383291290873100513672750771126818696604302006741657265763526401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (596665384966829412552213106523548537383291290873100513672750771126818696604302006741657265763526401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (596665384966829412552213106523548537383291290873100513672750771126818696604302006741657265763526401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (114343668718347533383495708208043147734391653829495135634598064058633189583321573121 : Int) * 596665384966829412552213106523548537383291290873100513672750771126818696604302006741657265763526401 = (114343668718347533383495708208043147734391653829495135634598064058633189583321573121 : Int) * 596665384966829412552213106523548537383291290873100513672750771126818696604302006741657265763526401 := rfl
  have hBridge19 : (q11EdgeS003G027082E2LogP3 * (q11EdgeS003G027082E2LogY ^ 2)) = q11EdgeS003G027082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082E2LogY ^ 2) 3 q11EdgeS003G027082E2LogP3 q11EdgeS003G027082E2LogP4 q11EdgeS003G027082E2LogP3_exact hBridge19
theorem q11EdgeS003G027082E2LogP5_exact : (q11EdgeS003G027082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G027082E2LogP5 := by
  have hBridge1 : q11EdgeS003G027082E2LogP5 = N3.frac (66491350362266429146295732721669387027594010546751005921082313578815885859489283177593051260904517982401) (2948923824671386954644165297838734884167604779738709333698274628736526809310410052946162680467624696167036642838459164973249) := rfl
  have hBridge2 : q11EdgeS003G027082E2LogP4 = N3.frac (114343668718347533383495708208043147734391653829495135634598064058633189583321573121) (596665384966829412552213106523548537383291290873100513672750771126818696604302006741657265763526401) := rfl
  have hBridge3 : q11EdgeS003G027082E2LogY = N3.frac (24114403041) (2223137658593) := rfl
  have hInt4 : (2223137658593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2223137658593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4942341049054366226739649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24114403041 : Int) * (24114403041 : Int) * (4942341049054366226739649 : Int) = (581504434023790047681 : Int) * 2223137658593 * 2223137658593 := rfl
  have hBridge8 : (q11EdgeS003G027082E2LogY * q11EdgeS003G027082E2LogY) = N3.frac (581504434023790047681) (4942341049054366226739649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082E2LogY ^ 2) = (q11EdgeS003G027082E2LogY * q11EdgeS003G027082E2LogY) := pow_two q11EdgeS003G027082E2LogY
  have hBridge10 : (q11EdgeS003G027082E2LogY ^ 2) = N3.frac (581504434023790047681) (4942341049054366226739649) := hBridge9.trans hBridge8
  have hInt11 : (596665384966829412552213106523548537383291290873100513672750771126818696604302006741657265763526401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4942341049054366226739649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2948923824671386954644165297838734884167604779738709333698274628736526809310410052946162680467624696167036642838459164973249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (114343668718347533383495708208043147734391653829495135634598064058633189583321573121 : Int) * (581504434023790047681 : Int) * (2948923824671386954644165297838734884167604779738709333698274628736526809310410052946162680467624696167036642838459164973249 : Int) = (66491350362266429146295732721669387027594010546751005921082313578815885859489283177593051260904517982401 : Int) * 596665384966829412552213106523548537383291290873100513672750771126818696604302006741657265763526401 * 4942341049054366226739649 := rfl
  have hBridge15 : (q11EdgeS003G027082E2LogP4 * (q11EdgeS003G027082E2LogY ^ 2)) = N3.frac (66491350362266429146295732721669387027594010546751005921082313578815885859489283177593051260904517982401) (2948923824671386954644165297838734884167604779738709333698274628736526809310410052946162680467624696167036642838459164973249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2948923824671386954644165297838734884167604779738709333698274628736526809310410052946162680467624696167036642838459164973249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2948923824671386954644165297838734884167604779738709333698274628736526809310410052946162680467624696167036642838459164973249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (66491350362266429146295732721669387027594010546751005921082313578815885859489283177593051260904517982401 : Int) * 2948923824671386954644165297838734884167604779738709333698274628736526809310410052946162680467624696167036642838459164973249 = (66491350362266429146295732721669387027594010546751005921082313578815885859489283177593051260904517982401 : Int) * 2948923824671386954644165297838734884167604779738709333698274628736526809310410052946162680467624696167036642838459164973249 := rfl
  have hBridge19 : (q11EdgeS003G027082E2LogP4 * (q11EdgeS003G027082E2LogY ^ 2)) = q11EdgeS003G027082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082E2LogY ^ 2) 4 q11EdgeS003G027082E2LogP4 q11EdgeS003G027082E2LogP5 q11EdgeS003G027082E2LogP4_exact hBridge19
theorem q11EdgeS003G027082E2LogP6_exact : (q11EdgeS003G027082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G027082E2LogP6 := by
  have hBridge1 : q11EdgeS003G027082E2LogP6 = N3.frac (38665015059887267233410198225545620044583344104082978610686842735557107660096742819369472468908717937710111120023641708862081) (14574587269207796542990996896753693530029073489559088875890061278392877889580386229538455177777790582763143110947865193727640957891731422001572649601) := rfl
  have hBridge2 : q11EdgeS003G027082E2LogP5 = N3.frac (66491350362266429146295732721669387027594010546751005921082313578815885859489283177593051260904517982401) (2948923824671386954644165297838734884167604779738709333698274628736526809310410052946162680467624696167036642838459164973249) := rfl
  have hBridge3 : q11EdgeS003G027082E2LogY = N3.frac (24114403041) (2223137658593) := rfl
  have hInt4 : (2223137658593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2223137658593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4942341049054366226739649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24114403041 : Int) * (24114403041 : Int) * (4942341049054366226739649 : Int) = (581504434023790047681 : Int) * 2223137658593 * 2223137658593 := rfl
  have hBridge8 : (q11EdgeS003G027082E2LogY * q11EdgeS003G027082E2LogY) = N3.frac (581504434023790047681) (4942341049054366226739649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082E2LogY ^ 2) = (q11EdgeS003G027082E2LogY * q11EdgeS003G027082E2LogY) := pow_two q11EdgeS003G027082E2LogY
  have hBridge10 : (q11EdgeS003G027082E2LogY ^ 2) = N3.frac (581504434023790047681) (4942341049054366226739649) := hBridge9.trans hBridge8
  have hInt11 : (2948923824671386954644165297838734884167604779738709333698274628736526809310410052946162680467624696167036642838459164973249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4942341049054366226739649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14574587269207796542990996896753693530029073489559088875890061278392877889580386229538455177777790582763143110947865193727640957891731422001572649601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (66491350362266429146295732721669387027594010546751005921082313578815885859489283177593051260904517982401 : Int) * (581504434023790047681 : Int) * (14574587269207796542990996896753693530029073489559088875890061278392877889580386229538455177777790582763143110947865193727640957891731422001572649601 : Int) = (38665015059887267233410198225545620044583344104082978610686842735557107660096742819369472468908717937710111120023641708862081 : Int) * 2948923824671386954644165297838734884167604779738709333698274628736526809310410052946162680467624696167036642838459164973249 * 4942341049054366226739649 := rfl
  have hBridge15 : (q11EdgeS003G027082E2LogP5 * (q11EdgeS003G027082E2LogY ^ 2)) = N3.frac (38665015059887267233410198225545620044583344104082978610686842735557107660096742819369472468908717937710111120023641708862081) (14574587269207796542990996896753693530029073489559088875890061278392877889580386229538455177777790582763143110947865193727640957891731422001572649601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14574587269207796542990996896753693530029073489559088875890061278392877889580386229538455177777790582763143110947865193727640957891731422001572649601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14574587269207796542990996896753693530029073489559088875890061278392877889580386229538455177777790582763143110947865193727640957891731422001572649601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38665015059887267233410198225545620044583344104082978610686842735557107660096742819369472468908717937710111120023641708862081 : Int) * 14574587269207796542990996896753693530029073489559088875890061278392877889580386229538455177777790582763143110947865193727640957891731422001572649601 = (38665015059887267233410198225545620044583344104082978610686842735557107660096742819369472468908717937710111120023641708862081 : Int) * 14574587269207796542990996896753693530029073489559088875890061278392877889580386229538455177777790582763143110947865193727640957891731422001572649601 := rfl
  have hBridge19 : (q11EdgeS003G027082E2LogP5 * (q11EdgeS003G027082E2LogY ^ 2)) = q11EdgeS003G027082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082E2LogY ^ 2) 5 q11EdgeS003G027082E2LogP5 q11EdgeS003G027082E2LogP6 q11EdgeS003G027082E2LogP5_exact hBridge19
def q11EdgeS003G027082E2LogPositive : QI := ⟨((-750196500109 : Rat) / 549755813888), ((-187549125027 : Rat) / 137438953472)⟩
theorem q11EdgeS003G027082E2LogPositive_exact : logPos q11EdgeS003G027082E2LogArgument q11EdgeS003G027082E2LogK = q11EdgeS003G027082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G027082E2LogArgument q11EdgeS003G027082E2LogK q11EdgeS003G027082E2LogDown q11EdgeS003G027082E2LogUp q11EdgeS003G027082E2LogY q11EdgeS003G027082E2LogH0 q11EdgeS003G027082E2LogP6 q11EdgeS003G027082E2LogPositive
    q11EdgeS003G027082E2LogDown_exact q11EdgeS003G027082E2LogUp_exact q11EdgeS003G027082E2LogY_exact q11EdgeS003G027082E2LogH0_exact q11EdgeS003G027082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082E2LogDown = N3.frac (1123626030817) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G027082E2LogUp = N3.frac (561813015409) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G027082E2LogY = N3.frac (24114403041) (2223137658593) := rfl
  have hBridge7 : q11EdgeS003G027082E2LogH0 = N3.frac (1135380202633210568678472972469149848486487699720264061692804981948316481697638212982366584550759341067922847507765118707595788) (1135335672498483977538003639667912930404527840199403093473835732063562821584507870384272631980035508024309107492806778514700865) := rfl
  have hBridge8 : q11EdgeS003G027082E2LogP6 = N3.frac (38665015059887267233410198225545620044583344104082978610686842735557107660096742819369472468908717937710111120023641708862081) (14574587269207796542990996896753693530029073489559088875890061278392877889580386229538455177777790582763143110947865193727640957891731422001572649601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1123626030817 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1123626030816 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G027082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2223137658593 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2223137658592 rfl
  have hInt15 : (0 : Int) * 2223137658593 ≤ (24114403041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24114403041 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G027082E2LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2223137658593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1135335672498483977538003639667912930404527840199403093473835732063562821584507870384272631980035508024309107492806778514700865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2524007488675388732165963016166836008170511382986584255461624288086489147426947429248272586231465712830163812558044014176931219245891782945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24114403041 : Int) * (1135380202633210568678472972469149848486487699720264061692804981948316481697638212982366584550759341067922847507765118707595788 : Int) * (2524007488675388732165963016166836008170511382986584255461624288086489147426947429248272586231465712830163812558044014176931219245891782945 : Int) = (27379015811069489144933507998546376385027248233543430538607988064514433071079947765659786445867614673107474901494630449676173859945991308 : Int) * 2223137658593 * 1135335672498483977538003639667912930404527840199403093473835732063562821584507870384272631980035508024309107492806778514700865 := rfl
  have hBridge21 : (q11EdgeS003G027082E2LogY * q11EdgeS003G027082E2LogH0) = N3.frac (27379015811069489144933507998546376385027248233543430538607988064514433071079947765659786445867614673107474901494630449676173859945991308) (2524007488675388732165963016166836008170511382986584255461624288086489147426947429248272586231465712830163812558044014176931219245891782945) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2524007488675388732165963016166836008170511382986584255461624288086489147426947429248272586231465712830163812558044014176931219245891782945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2524007488675388732165963016166836008170511382986584255461624288086489147426947429248272586231465712830163812558044014176931219245891782945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (27379015811069489144933507998546376385027248233543430538607988064514433071079947765659786445867614673107474901494630449676173859945991308 : Int) * (2524007488675388732165963016166836008170511382986584255461624288086489147426947429248272586231465712830163812558044014176931219245891782945 : Int) = (54758031622138978289867015997092752770054496467086861077215976129028866142159895531319572891735229346214949802989260899352347719891982616 : Int) * 1 * 2524007488675388732165963016166836008170511382986584255461624288086489147426947429248272586231465712830163812558044014176931219245891782945 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G027082E2LogY * q11EdgeS003G027082E2LogH0)) = N3.frac (54758031622138978289867015997092752770054496467086861077215976129028866142159895531319572891735229346214949802989260899352347719891982616) (2524007488675388732165963016166836008170511382986584255461624288086489147426947429248272586231465712830163812558044014176931219245891782945) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2223137658593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (14574587269207796542990996896753693530029073489559088875890061278392877889580386229538455177777790582763143110947865193727640957891731422001572649601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (32401313816625966572565724506127935196973527372795520875468623199325634893408699033592740698979194921000738959970015051675468068872791499103382625797754355671393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24114403041 : Int) * (38665015059887267233410198225545620044583344104082978610686842735557107660096742819369472468908717937710111120023641708862081 : Int) * (32401313816625966572565724506127935196973527372795520875468623199325634893408699033592740698979194921000738959970015051675468068872791499103382625797754355671393 : Int) = (932383756740456314090526540890510103887331148641447999925884755561007075787801289397598120606818165788527952169146021616078202715988321 : Int) * 2223137658593 * 14574587269207796542990996896753693530029073489559088875890061278392877889580386229538455177777790582763143110947865193727640957891731422001572649601 := rfl
  have hBridge31 : (q11EdgeS003G027082E2LogY * q11EdgeS003G027082E2LogP6) = N3.frac (932383756740456314090526540890510103887331148641447999925884755561007075787801289397598120606818165788527952169146021616078202715988321) (32401313816625966572565724506127935196973527372795520875468623199325634893408699033592740698979194921000738959970015051675468068872791499103382625797754355671393) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2223137658593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2223137658593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4942341049054366226739649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (24114403041 : Int) * (24114403041 : Int) * (4942341049054366226739649 : Int) = (581504434023790047681 : Int) * 2223137658593 * 2223137658593 := rfl
  have hBridge36 : (q11EdgeS003G027082E2LogY * q11EdgeS003G027082E2LogY) = N3.frac (581504434023790047681) (4942341049054366226739649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G027082E2LogY ^ 2) = (q11EdgeS003G027082E2LogY * q11EdgeS003G027082E2LogY) := pow_two q11EdgeS003G027082E2LogY
  have hBridge38 : (q11EdgeS003G027082E2LogY ^ 2) = N3.frac (581504434023790047681) (4942341049054366226739649) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4942341049054366226739649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4942341049054366226739649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4942341049054366226739649 - (581504434023790047681 : Int) * 1) * (4942341049054366226739649 : Int) = (4941759544620342436691968 : Int) * 1 * 4942341049054366226739649 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G027082E2LogY ^ 2)) = N3.frac (4941759544620342436691968) (4942341049054366226739649) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (32401313816625966572565724506127935196973527372795520875468623199325634893408699033592740698979194921000738959970015051675468068872791499103382625797754355671393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4942341049054366226739649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (32397501552869670495700968832145466450944795154094898914225909102359439717457527774168683691411557670504263524387262860176333416981409997696258469152274803326976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4941759544620342436691968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (932383756740456314090526540890510103887331148641447999925884755561007075787801289397598120606818165788527952169146021616078202715988321 : Int) * 4942341049054366226739649 * (32397501552869670495700968832145466450944795154094898914225909102359439717457527774168683691411557670504263524387262860176333416981409997696258469152274803326976 : Int) = (932383756740456314090526540890510103887331148641447999925884755561007075787801289397598120606818165788527952169146021616078202715988321 : Int) * 32401313816625966572565724506127935196973527372795520875468623199325634893408699033592740698979194921000738959970015051675468068872791499103382625797754355671393 * (4941759544620342436691968 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G027082E2LogY * q11EdgeS003G027082E2LogP6) / ((1 : Rat) - (q11EdgeS003G027082E2LogY ^ 2))) = N3.frac (932383756740456314090526540890510103887331148641447999925884755561007075787801289397598120606818165788527952169146021616078202715988321) (32397501552869670495700968832145466450944795154094898914225909102359439717457527774168683691411557670504263524387262860176333416981409997696258469152274803326976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (32397501552869670495700968832145466450944795154094898914225909102359439717457527774168683691411557670504263524387262860176333416981409997696258469152274803326976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (16198750776434835247850484416072733225472397577047449457112954551179719858728763887084341845705778835252131762193631430088166708490704998848129234576137401663488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (932383756740456314090526540890510103887331148641447999925884755561007075787801289397598120606818165788527952169146021616078202715988321 : Int) * (16198750776434835247850484416072733225472397577047449457112954551179719858728763887084341845705778835252131762193631430088166708490704998848129234576137401663488 : Int) = (932383756740456314090526540890510103887331148641447999925884755561007075787801289397598120606818165788527952169146021616078202715988321 : Int) * 1 * 32397501552869670495700968832145466450944795154094898914225909102359439717457527774168683691411557670504263524387262860176333416981409997696258469152274803326976 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G027082E2LogY * q11EdgeS003G027082E2LogP6) / ((1 : Rat) - (q11EdgeS003G027082E2LogY ^ 2)))) = N3.frac (932383756740456314090526540890510103887331148641447999925884755561007075787801289397598120606818165788527952169146021616078202715988321) (16198750776434835247850484416072733225472397577047449457112954551179719858728763887084341845705778835252131762193631430088166708490704998848129234576137401663488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge60 : (q11EdgeS003G027082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS003G027082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge61 : (q11EdgeS003G027082E2LogK : Rat) = N3.frac (-2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge65 : (q11EdgeS003G027082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((561813015409 : Int) * 1099511627776 - (1123626030817 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G027082E2LogUp - q11EdgeS003G027082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1123626030817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1123626030817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1123626030817 : Int) = (1 : Int) * 1099511627776 * (1123626030817 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G027082E2LogUp - q11EdgeS003G027082E2LogDown) / q11EdgeS003G027082E2LogDown) = N3.frac (1) (1123626030817) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2524007488675388732165963016166836008170511382986584255461624288086489147426947429248272586231465712830163812558044014176931219245891782945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (16198750776434835247850484416072733225472397577047449457112954551179719858728763887084341845705778835252131762193631430088166708490704998848129234576137401663488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (6236519048927411570422436500188002291806873067163268040988487502204192145610574096527471610596724851572070728444548100583944182768921424556529755311812899640442880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((54758031622138978289867015997092752770054496467086861077215976129028866142159895531319572891735229346214949802989260899352347719891982616 : Int) * 16198750776434835247850484416072733225472397577047449457112954551179719858728763887084341845705778835252131762193631430088166708490704998848129234576137401663488 - (932383756740456314090526540890510103887331148641447999925884755561007075787801289397598120606818165788527952169146021616078202715988321 : Int) * 2524007488675388732165963016166836008170511382986584255461624288086489147426947429248272586231465712830163812558044014176931219245891782945) * (6236519048927411570422436500188002291806873067163268040988487502204192145610574096527471610596724851572070728444548100583944182768921424556529755311812899640442880 : Int) = (135300512706663914211645968903668290226128791053850962026244652387745512305217891645838453309175144234424255484124072524769287585239166296071663111850608345910559 : Int) * 2524007488675388732165963016166836008170511382986584255461624288086489147426947429248272586231465712830163812558044014176931219245891782945 * 16198750776434835247850484416072733225472397577047449457112954551179719858728763887084341845705778835252131762193631430088166708490704998848129234576137401663488 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G027082E2LogY * q11EdgeS003G027082E2LogH0)) - ((2 : Rat) * ((q11EdgeS003G027082E2LogY * q11EdgeS003G027082E2LogP6) / ((1 : Rat) - (q11EdgeS003G027082E2LogY ^ 2))))) = N3.frac (135300512706663914211645968903668290226128791053850962026244652387745512305217891645838453309175144234424255484124072524769287585239166296071663111850608345910559) (6236519048927411570422436500188002291806873067163268040988487502204192145610574096527471610596724851572070728444548100583944182768921424556529755311812899640442880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G027082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (6236519048927411570422436500188002291806873067163268040988487502204192145610574096527471610596724851572070728444548100583944182768921424556529755311812899640442880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (594760804074040562669986391085434178524672800747229389284943342419070448456818971302745019015953526646811554760412988718408983494655744987156844645673074688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((135300512706663914211645968903668290226128791053850962026244652387745512305217891645838453309175144234424255484124072524769287585239166296071663111850608345910559 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 6236519048927411570422436500188002291806873067163268040988487502204192145610574096527471610596724851572070728444548100583944182768921424556529755311812899640442880) * (594760804074040562669986391085434178524672800747229389284943342419070448456818971302745019015953526646811554760412988718408983494655744987156844645673074688000000000000000000000 : Int) = (-811610286506480214343027274552263949652411410150973706640998652870097380591022910186154124407440427077995523275519472846526290856880894818933557508846898111503147102884286763793 : Int) * 6236519048927411570422436500188002291806873067163268040988487502204192145610574096527471610596724851572070728444548100583944182768921424556529755311812899640442880 * 250000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G027082E2LogY * q11EdgeS003G027082E2LogH0)) - ((2 : Rat) * ((q11EdgeS003G027082E2LogY * q11EdgeS003G027082E2LogP6) / ((1 : Rat) - (q11EdgeS003G027082E2LogY ^ 2))))) + ((q11EdgeS003G027082E2LogK : Rat) * L2.hi)) = N3.frac (-811610286506480214343027274552263949652411410150973706640998652870097380591022910186154124407440427077995523275519472846526290856880894818933557508846898111503147102884286763793) (594760804074040562669986391085434178524672800747229389284943342419070448456818971302745019015953526646811554760412988718408983494655744987156844645673074688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2524007488675388732165963016166836008170511382986584255461624288086489147426947429248272586231465712830163812558044014176931219245891782945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (16198750776434835247850484416072733225472397577047449457112954551179719858728763887084341845705778835252131762193631430088166708490704998848129234576137401663488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (6236519048927411570422436500188002291806873067163268040988487502204192145610574096527471610596724851572070728444548100583944182768921424556529755311812899640442880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((54758031622138978289867015997092752770054496467086861077215976129028866142159895531319572891735229346214949802989260899352347719891982616 : Int) * 16198750776434835247850484416072733225472397577047449457112954551179719858728763887084341845705778835252131762193631430088166708490704998848129234576137401663488 + (932383756740456314090526540890510103887331148641447999925884755561007075787801289397598120606818165788527952169146021616078202715988321 : Int) * 2524007488675388732165963016166836008170511382986584255461624288086489147426947429248272586231465712830163812558044014176931219245891782945) * (6236519048927411570422436500188002291806873067163268040988487502204192145610574096527471610596724851572070728444548100583944182768921424556529755311812899640442880 : Int) = (135300512706663914211646686839160980377490640759287447719024645632729966220177834577100235284623500841417091634676939774756944751762336538508307492066699656917729 : Int) * 2524007488675388732165963016166836008170511382986584255461624288086489147426947429248272586231465712830163812558044014176931219245891782945 * 16198750776434835247850484416072733225472397577047449457112954551179719858728763887084341845705778835252131762193631430088166708490704998848129234576137401663488 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G027082E2LogY * q11EdgeS003G027082E2LogH0)) + ((2 : Rat) * ((q11EdgeS003G027082E2LogY * q11EdgeS003G027082E2LogP6) / ((1 : Rat) - (q11EdgeS003G027082E2LogY ^ 2))))) = N3.frac (135300512706663914211646686839160980377490640759287447719024645632729966220177834577100235284623500841417091634676939774756944751762336538508307492066699656917729) (6236519048927411570422436500188002291806873067163268040988487502204192145610574096527471610596724851572070728444548100583944182768921424556529755311812899640442880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (6236519048927411570422436500188002291806873067163268040988487502204192145610574096527471610596724851572070728444548100583944182768921424556529755311812899640442880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1123626030817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (6236519048927411570422436500188002291806873067163268040988487502204192145610574096527471610596724851572070728444548100583944182768921424556529755311812899640442880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((135300512706663914211646686839160980377490640759287447719024645632729966220177834577100235284623500841417091634676939774756944751762336538508307492066699656917729 : Int) * 1123626030817 + (1 : Int) * 6236519048927411570422436500188002291806873067163268040988487502204192145610574096527471610596724851572070728444548100583944182768921424556529755311812899640442880) * (6236519048927411570422436500188002291806873067163268040988487502204192145610574096527471610596724851572070728444548100583944182768921424556529755311812899640442880 : Int) = (135300512712214265376431267941107714149667065685949865731964478046915533298767660270620958104582594408064124017525390937513795000782998269991193118999899307078369 : Int) * 6236519048927411570422436500188002291806873067163268040988487502204192145610574096527471610596724851572070728444548100583944182768921424556529755311812899640442880 * 1123626030817 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G027082E2LogY * q11EdgeS003G027082E2LogH0)) + ((2 : Rat) * ((q11EdgeS003G027082E2LogY * q11EdgeS003G027082E2LogP6) / ((1 : Rat) - (q11EdgeS003G027082E2LogY ^ 2))))) + ((q11EdgeS003G027082E2LogUp - q11EdgeS003G027082E2LogDown) / q11EdgeS003G027082E2LogDown)) = N3.frac (135300512712214265376431267941107714149667065685949865731964478046915533298767660270620958104582594408064124017525390937513795000782998269991193118999899307078369) (6236519048927411570422436500188002291806873067163268040988487502204192145610574096527471610596724851572070728444548100583944182768921424556529755311812899640442880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G027082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (6236519048927411570422436500188002291806873067163268040988487502204192145610574096527471610596724851572070728444548100583944182768921424556529755311812899640442880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (594760804074040562669986391085434178524672800747229389284943342419070448456818971302745019015953526646811554760412988718408983494655744987156844645673074688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((135300512712214265376431267941107714149667065685949865731964478046915533298767660270620958104582594408064124017525390937513795000782998269991193118999899307078369 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 6236519048927411570422436500188002291806873067163268040988487502204192145610574096527471610596724851572070728444548100583944182768921424556529755311812899640442880) * (594760804074040562669986391085434178524672800747229389284943342419070448456818971302745019015953526646811554760412988718408983494655744987156844645673074688000000000000000000000 : Int) = (-811610286505950891606548627593407915653504020735950388513430067303243232005176319797933252569192307879511597288791303584986006807614754055165607606056148198260724091998702333167 : Int) * 6236519048927411570422436500188002291806873067163268040988487502204192145610574096527471610596724851572070728444548100583944182768921424556529755311812899640442880 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G027082E2LogY * q11EdgeS003G027082E2LogH0)) + ((2 : Rat) * ((q11EdgeS003G027082E2LogY * q11EdgeS003G027082E2LogP6) / ((1 : Rat) - (q11EdgeS003G027082E2LogY ^ 2))))) + ((q11EdgeS003G027082E2LogUp - q11EdgeS003G027082E2LogDown) / q11EdgeS003G027082E2LogDown)) + ((q11EdgeS003G027082E2LogK : Rat) * L2.lo)) = N3.frac (-811610286505950891606548627593407915653504020735950388513430067303243232005176319797933252569192307879511597288791303584986006807614754055165607606056148198260724091998702333167) (594760804074040562669986391085434178524672800747229389284943342419070448456818971302745019015953526646811554760412988718408983494655744987156844645673074688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (594760804074040562669986391085434178524672800747229389284943342419070448456818971302745019015953526646811554760412988718408983494655744987156844645673074688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (-1500393000218 : Int) * 594760804074040562669986391085434178524672800747229389284943342419070448456818971302745019015953526646811554760412988718408983494655744987156844645673074688000000000000000000000 ≤ (-811610286506480214343027274552263949652411410150973706640998652870097380591022910186154124407440427077995523275519472846526290856880894818933557508846898111503147102884286763793 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 234008389610432863380279807468269471183745540079273150870070809559955661739070555961138429391912782737933398480287225881437077829091414712793219761868660744919315769187350085632 rfl
  have hInt114 : (-811610286506480214343027274552263949652411410150973706640998652870097380591022910186154124407440427077995523275519472846526290856880894818933557508846898111503147102884286763793 : Int) * 1099511627776 < ((-1500393000218 : Int)+1) * 594760804074040562669986391085434178524672800747229389284943342419070448456818971302745019015953526646811554760412988718408983494655744987156844645673074688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 360752414463607699289706583617164707340927260667956238414872532859114786717748415341606589624040743908878156280125762836971905665564330274363624883804413943080684230812649914367 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G027082E2LogY * q11EdgeS003G027082E2LogH0)) - ((2 : Rat) * ((q11EdgeS003G027082E2LogY * q11EdgeS003G027082E2LogP6) / ((1 : Rat) - (q11EdgeS003G027082E2LogY ^ 2))))) + ((q11EdgeS003G027082E2LogK : Rat) * L2.hi))) = N3.frac (-1500393000218) 1099511627776 := root129_rdn_cert (-1500393000218 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (594760804074040562669986391085434178524672800747229389284943342419070448456818971302745019015953526646811554760412988718408983494655744987156844645673074688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((-1500393000216 : Int)-1) * 594760804074040562669986391085434178524672800747229389284943342419070448456818971302745019015953526646811554760412988718408983494655744987156844645673074688000000000000000000000 < (-811610286505950891606548627593407915653504020735950388513430067303243232005176319797933252569192307879511597288791303584986006807614754055165607606056148198260724091998702333167 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221244089140876112708123457361097633846073682771667699278872050343638286054498156148460326471497149129718200908479825169051103746482150481514777341102888854087220379862756753407 rfl
  have hInt118 : (-811610286505950891606548627593407915653504020735950388513430067303243232005176319797933252569192307879511597288791303584986006807614754055165607606056148198260724091998702333167 : Int) * 1099511627776 ≤ (-1500393000216 : Int) * 594760804074040562669986391085434178524672800747229389284943342419070448456818971302745019015953526646811554760412988718408983494655744987156844645673074688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 373516714933164449961862933724336544678599117975561690006071292075432162402320815154284692544456377517093353851933163549357879748173594505642067304570185833912779620137243246592 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G027082E2LogY * q11EdgeS003G027082E2LogH0)) + ((2 : Rat) * ((q11EdgeS003G027082E2LogY * q11EdgeS003G027082E2LogP6) / ((1 : Rat) - (q11EdgeS003G027082E2LogY ^ 2))))) + ((q11EdgeS003G027082E2LogUp - q11EdgeS003G027082E2LogDown) / q11EdgeS003G027082E2LogDown)) + ((q11EdgeS003G027082E2LogK : Rat) * L2.lo))) = N3.frac (-1500393000216) 1099511627776 := root129_rup_cert (-1500393000216 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G027082E2LogPositive.lo = N3.frac (-750196500109) (549755813888) := rfl
  have hBridge121 : q11EdgeS003G027082E2LogPositive.hi = N3.frac (-187549125027) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (-1500393000218 : Int) * 549755813888 = (-750196500109 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G027082E2LogY * q11EdgeS003G027082E2LogH0)) - ((2 : Rat) * ((q11EdgeS003G027082E2LogY * q11EdgeS003G027082E2LogP6) / ((1 : Rat) - (q11EdgeS003G027082E2LogY ^ 2))))) + ((q11EdgeS003G027082E2LogK : Rat) * L2.hi))) = q11EdgeS003G027082E2LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (-1500393000216 : Int) * 137438953472 = (-187549125027 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G027082E2LogY * q11EdgeS003G027082E2LogH0)) + ((2 : Rat) * ((q11EdgeS003G027082E2LogY * q11EdgeS003G027082E2LogP6) / ((1 : Rat) - (q11EdgeS003G027082E2LogY ^ 2))))) + ((q11EdgeS003G027082E2LogUp - q11EdgeS003G027082E2LogDown) / q11EdgeS003G027082E2LogDown)) + ((q11EdgeS003G027082E2LogK : Rat) * L2.lo))) = q11EdgeS003G027082E2LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G027082E2LogValue : QI := ⟨((-750196500109 : Rat) / 549755813888), ((-187549125027 : Rat) / 137438953472)⟩
theorem q11EdgeS003G027082E2LogValue_exact : logI q11EdgeS003G027082E2LogArgument = q11EdgeS003G027082E2LogValue := by
  refine q11LogI082_exact q11EdgeS003G027082E2LogArgument q11EdgeS003G027082E2LogK q11EdgeS003G027082E2LogPositive q11EdgeS003G027082E2LogValue q11EdgeS003G027082E2LogK_exact q11EdgeS003G027082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082E2LogArgument = N3.frac (4226989159538342478746137605815441) (16545090996207156684231786025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (16545090996207156684231786025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16545090996207156684231786024999999 rfl
  have hInt7 : (0 : Int) * 16545090996207156684231786025000000 < (4226989159538342478746137605815441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4226989159538342478746137605815440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G027082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G027082E2LogPositive.lo = N3.frac (-750196500109) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G027082E2LogPositive.hi = N3.frac (-187549125027) (137438953472) := rfl
  have hBridge11 : q11EdgeS003G027082E2LogValue.lo = N3.frac (-750196500109) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G027082E2LogValue.hi = N3.frac (-187549125027) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-750196500109 : Int) * 549755813888 = (-750196500109 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G027082E2LogPositive.lo = q11EdgeS003G027082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-187549125027 : Int) * 137438953472 = (-187549125027 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS003G027082E2LogPositive.hi = q11EdgeS003G027082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G027082E2AtanMagnitude : Rat := ((338580087203927 : Rat) / 383975750000000)
def q11EdgeS003G027082E2AtanReduced : Rat := ((338580087203927 : Rat) / 383975750000000)
def q11EdgeS003G027082E2AtanRatio : Rat := ((202393098815708 : Rat) / 2551643261611781)
def q11EdgeS003G027082E2AtanDown : Rat := ((87211864165 : Rat) / 1099511627776)
def q11EdgeS003G027082E2AtanUp : Rat := ((43605932083 : Rat) / 549755813888)
def q11EdgeS003G027082E2AtanIndex : Nat := 3
theorem q11EdgeS003G027082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G027082E2AtanArgument = q11EdgeS003G027082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS003G027082E2AtanArgument = N3.frac (338580087203927) (383975750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (383975750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 383975749999999 rfl
  have hInt5 : (0 : Int) * 383975750000000 ≤ (338580087203927 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 338580087203927 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G027082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G027082E2AtanMagnitude = N3.frac (338580087203927) (383975750000000) := rfl
  have hInt8 : (383975750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (383975750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (338580087203927 : Int) * 383975750000000 = (338580087203927 : Int) * 383975750000000 := rfl
  have hBridge11 : q11EdgeS003G027082E2AtanArgument = q11EdgeS003G027082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G027082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS003G027082E2AtanMagnitude = q11EdgeS003G027082E2AtanReduced := by
  have hBridge1 : q11EdgeS003G027082E2AtanMagnitude = N3.frac (338580087203927) (383975750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (383975750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 383975749999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (338580087203927 : Int) * 1 ≤ (1 : Int) * 383975750000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45395662796073 rfl
  have hBridge6 : q11EdgeS003G027082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G027082E2AtanReduced = N3.frac (338580087203927) (383975750000000) := rfl
  have hInt8 : (383975750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (383975750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (338580087203927 : Int) * 383975750000000 = (338580087203927 : Int) * 383975750000000 := rfl
  have hBridge11 : q11EdgeS003G027082E2AtanMagnitude = q11EdgeS003G027082E2AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G027082E2AtanIndex_exact : atIdx q11EdgeS003G027082E2AtanReduced = q11EdgeS003G027082E2AtanIndex := by
  have hBridge1 : q11EdgeS003G027082E2AtanReduced = N3.frac (338580087203927) (383975750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (383975750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 383975749999999 rfl
  have hInt12 : (1 : Int) * 383975750000000 ≤ (338580087203927 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2324664947631416 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G027082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (383975750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 383975749999999 rfl
  have hInt24 : (3 : Int) * 383975750000000 ≤ (338580087203927 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1556713447631416 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS003G027082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (383975750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 383975749999999 rfl
  have hInt36 : (5 : Int) * 383975750000000 ≤ (338580087203927 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 788761947631416 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS003G027082E2AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS003G027082E2AtanIndex]
theorem q11EdgeS003G027082E2AtanRatio_exact : (q11EdgeS003G027082E2AtanReduced - (q11EdgeS003G027082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS003G027082E2AtanReduced * ((q11EdgeS003G027082E2AtanIndex : Rat) / 4)) = q11EdgeS003G027082E2AtanRatio := by
  have hBridge1 : q11EdgeS003G027082E2AtanReduced = N3.frac (338580087203927) (383975750000000) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS003G027082E2AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS003G027082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS003G027082E2AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G027082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (383975750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (383975750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((338580087203927 : Int) * 4 - (3 : Int) * 383975750000000) * (383975750000000 : Int) = (50598274703927 : Int) * 383975750000000 * 4 := rfl
  have hBridge16 : (q11EdgeS003G027082E2AtanReduced - ((q11EdgeS003G027082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (50598274703927) (383975750000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (383975750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1535903000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (338580087203927 : Int) * (3 : Int) * (1535903000000000 : Int) = (1015740261611781 : Int) * 383975750000000 * 4 := rfl
  have hBridge22 : (q11EdgeS003G027082E2AtanReduced * ((q11EdgeS003G027082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (1015740261611781) (1535903000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1535903000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1535903000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1535903000000000 + (1015740261611781 : Int) * 1) * (1535903000000000 : Int) = (2551643261611781 : Int) * 1 * 1535903000000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G027082E2AtanReduced * ((q11EdgeS003G027082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2551643261611781) (1535903000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (383975750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1535903000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2551643261611781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2551643261611781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (50598274703927 : Int) * 1535903000000000 * (2551643261611781 : Int) = (202393098815708 : Int) * 383975750000000 * (2551643261611781 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G027082E2AtanReduced - ((q11EdgeS003G027082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G027082E2AtanReduced * ((q11EdgeS003G027082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (202393098815708) (2551643261611781) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G027082E2AtanRatio = N3.frac (202393098815708) (2551643261611781) := rfl
  have hInt35 : (2551643261611781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2551643261611781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (202393098815708 : Int) * 2551643261611781 = (202393098815708 : Int) * 2551643261611781 := rfl
  have hBridge38 : ((q11EdgeS003G027082E2AtanReduced - ((q11EdgeS003G027082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G027082E2AtanReduced * ((q11EdgeS003G027082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G027082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G027082E2AtanDown_exact : rdn q11EdgeS003G027082E2AtanRatio = q11EdgeS003G027082E2AtanDown := by
  have hBridge1 : q11EdgeS003G027082E2AtanRatio = N3.frac (202393098815708) (2551643261611781) := rfl
  have hInt2 : 0 < (2551643261611781 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (87211864165 : Int) * 2551643261611781 ≤ (202393098815708 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 263717382177543 rfl
  have hInt4 : (202393098815708 : Int) * 1099511627776 < ((87211864165 : Int)+1) * 2551643261611781 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2287925879434237 rfl
  have hBridge5 : (rdn q11EdgeS003G027082E2AtanRatio) = N3.frac (87211864165) 1099511627776 := root129_rdn_cert (87211864165 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G027082E2AtanDown = N3.frac (87211864165) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (87211864165 : Int) * 1099511627776 = (87211864165 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G027082E2AtanRatio) = q11EdgeS003G027082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G027082E2AtanUp_exact : rup q11EdgeS003G027082E2AtanRatio = q11EdgeS003G027082E2AtanUp := by
  have hBridge1 : q11EdgeS003G027082E2AtanRatio = N3.frac (202393098815708) (2551643261611781) := rfl
  have hInt2 : 0 < (2551643261611781 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((87211864166 : Int)-1) * 2551643261611781 < (202393098815708 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263717382177542 rfl
  have hInt4 : (202393098815708 : Int) * 1099511627776 ≤ (87211864166 : Int) * 2551643261611781 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2287925879434238 rfl
  have hBridge5 : (rup q11EdgeS003G027082E2AtanRatio) = N3.frac (87211864166) 1099511627776 := root129_rup_cert (87211864166 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G027082E2AtanUp = N3.frac (43605932083) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (87211864166 : Int) * 549755813888 = (43605932083 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G027082E2AtanRatio) = q11EdgeS003G027082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G027082E2AtanH0 : Rat := ((1785760414181463345954217886389359357778074614201443063436198802180634307441225477586308794763366357474190184822104491721593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS003G027082E2AtanH1 : Rat := ((491558761657151896545979664908710530010713556957564225179131750580302747648513751671131877318904671 : Rat) / (693 * 2 ^ 320))
def q11EdgeS003G027082E2AtanH2 : Rat := ((1218949358554188994051580444272132255580726762150437732125710855334408590893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G027082E2AtanH3 : Rat := ((143984293170856841702471312790132813310125846750799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G027082E2AtanH4 : Rat := ((13229730832500711221442911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G027082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G027082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G027082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G027082E2AtanP1 : Rat := ((7605909251134411147225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G027082E2AtanP2 : Rat := ((57849855536492018977250367313448340625200625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G027082E2AtanP3 : Rat := ((440000751401793880676196537415293443718465790052687664752037015625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G027082E2AtanP4 : Rat := ((3346605785592996300806050521845820367801489020118980843509002700450546537300821500390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G027082E2AtanP5 : Rat := ((25453979904541714208060895430597025174008174509905351108594340262314637023645515804177609473974324691884765625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G027082E2AtanP6 : Rat := ((193600661234143219650900051121495089521555965774822145118665178576053255242652252195918837576132940847538981255185172870156494140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G027082E2AtanH6_exact : hsum (-q11EdgeS003G027082E2AtanDown ^ 2) 6 0 = q11EdgeS003G027082E2AtanH6 := by
  have hBridge1 : q11EdgeS003G027082E2AtanDown = N3.frac (87211864165) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87211864165 : Int) * (87211864165 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7605909251134411147225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G027082E2AtanDown * q11EdgeS003G027082E2AtanDown) = N3.frac (7605909251134411147225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082E2AtanDown ^ 2) = (q11EdgeS003G027082E2AtanDown * q11EdgeS003G027082E2AtanDown) := pow_two q11EdgeS003G027082E2AtanDown
  have hBridge8 : (q11EdgeS003G027082E2AtanDown ^ 2) = N3.frac (7605909251134411147225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082E2AtanDown ^ 2)) = N3.frac (-7605909251134411147225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7605909251134411147225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G027082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G027082E2AtanH5_exact : hsum (-q11EdgeS003G027082E2AtanDown ^ 2) 5 1 = q11EdgeS003G027082E2AtanH5 := by
  have hBridge1 : q11EdgeS003G027082E2AtanDown = N3.frac (87211864165) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87211864165 : Int) * (87211864165 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7605909251134411147225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G027082E2AtanDown * q11EdgeS003G027082E2AtanDown) = N3.frac (7605909251134411147225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082E2AtanDown ^ 2) = (q11EdgeS003G027082E2AtanDown * q11EdgeS003G027082E2AtanDown) := pow_two q11EdgeS003G027082E2AtanDown
  have hBridge8 : (q11EdgeS003G027082E2AtanDown ^ 2) = N3.frac (7605909251134411147225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082E2AtanDown ^ 2)) = N3.frac (-7605909251134411147225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7605909251134411147225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-7605909251134411147225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G027082E2AtanDown ^ 2)) * q11EdgeS003G027082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G027082E2AtanDown ^ 2)) * q11EdgeS003G027082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G027082E2AtanDown ^ 2)) * q11EdgeS003G027082E2AtanH6)) = q11EdgeS003G027082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082E2AtanDown ^ 2) 5 0 q11EdgeS003G027082E2AtanH6 q11EdgeS003G027082E2AtanH5 q11EdgeS003G027082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_76c8d736ed0ba192 : q11EdgeS003G027082E2AtanH4 = N3.frac (13229730832500711221442911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G027082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082E2AtanH4_exact : hsum (-q11EdgeS003G027082E2AtanDown ^ 2) 4 2 = q11EdgeS003G027082E2AtanH4 := by
  have hBridge1 : q11EdgeS003G027082E2AtanDown = N3.frac (87211864165) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87211864165 : Int) * (87211864165 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7605909251134411147225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G027082E2AtanDown * q11EdgeS003G027082E2AtanDown) = N3.frac (7605909251134411147225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082E2AtanDown ^ 2) = (q11EdgeS003G027082E2AtanDown * q11EdgeS003G027082E2AtanDown) := pow_two q11EdgeS003G027082E2AtanDown
  have hBridge8 : (q11EdgeS003G027082E2AtanDown ^ 2) = N3.frac (7605909251134411147225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082E2AtanDown ^ 2)) = N3.frac (-7605909251134411147225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7605909251134411147225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082E2AtanH4 = N3.frac (13229730832500711221442911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_76c8d736ed0ba192
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7605909251134411147225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-7605909251134411147225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G027082E2AtanDown ^ 2)) * q11EdgeS003G027082E2AtanH5) = N3.frac (-7605909251134411147225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-7605909251134411147225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13229730832500711221442911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G027082E2AtanDown ^ 2)) * q11EdgeS003G027082E2AtanH5)) = N3.frac (13229730832500711221442911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13229730832500711221442911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13229730832500711221442911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G027082E2AtanDown ^ 2)) * q11EdgeS003G027082E2AtanH5)) = q11EdgeS003G027082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082E2AtanDown ^ 2) 4 1 q11EdgeS003G027082E2AtanH5 q11EdgeS003G027082E2AtanH4 q11EdgeS003G027082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_dc1c45eeea0b1980 : q11EdgeS003G027082E2AtanH3 = N3.frac (143984293170856841702471312790132813310125846750799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G027082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082E2AtanH3_exact : hsum (-q11EdgeS003G027082E2AtanDown ^ 2) 3 3 = q11EdgeS003G027082E2AtanH3 := by
  have hBridge1 : q11EdgeS003G027082E2AtanDown = N3.frac (87211864165) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87211864165 : Int) * (87211864165 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7605909251134411147225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G027082E2AtanDown * q11EdgeS003G027082E2AtanDown) = N3.frac (7605909251134411147225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082E2AtanDown ^ 2) = (q11EdgeS003G027082E2AtanDown * q11EdgeS003G027082E2AtanDown) := pow_two q11EdgeS003G027082E2AtanDown
  have hBridge8 : (q11EdgeS003G027082E2AtanDown ^ 2) = N3.frac (7605909251134411147225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082E2AtanDown ^ 2)) = N3.frac (-7605909251134411147225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7605909251134411147225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082E2AtanH3 = N3.frac (143984293170856841702471312790132813310125846750799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dc1c45eeea0b1980
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082E2AtanH4 = N3.frac (13229730832500711221442911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_76c8d736ed0ba192
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-7605909251134411147225 : Int) * (13229730832500711221442911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-100624132128935314241926521254172233687353571975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G027082E2AtanDown ^ 2)) * q11EdgeS003G027082E2AtanH4) = N3.frac (-100624132128935314241926521254172233687353571975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-100624132128935314241926521254172233687353571975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143984293170856841702471312790132813310125846750799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G027082E2AtanDown ^ 2)) * q11EdgeS003G027082E2AtanH4)) = N3.frac (143984293170856841702471312790132813310125846750799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143984293170856841702471312790132813310125846750799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143984293170856841702471312790132813310125846750799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G027082E2AtanDown ^ 2)) * q11EdgeS003G027082E2AtanH4)) = q11EdgeS003G027082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082E2AtanDown ^ 2) 3 2 q11EdgeS003G027082E2AtanH4 q11EdgeS003G027082E2AtanH3 q11EdgeS003G027082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_78c389d1f3a1e870 : q11EdgeS003G027082E2AtanH2 = N3.frac (1218949358554188994051580444272132255580726762150437732125710855334408590893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G027082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082E2AtanH2_exact : hsum (-q11EdgeS003G027082E2AtanDown ^ 2) 2 4 = q11EdgeS003G027082E2AtanH2 := by
  have hBridge1 : q11EdgeS003G027082E2AtanDown = N3.frac (87211864165) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87211864165 : Int) * (87211864165 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7605909251134411147225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G027082E2AtanDown * q11EdgeS003G027082E2AtanDown) = N3.frac (7605909251134411147225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082E2AtanDown ^ 2) = (q11EdgeS003G027082E2AtanDown * q11EdgeS003G027082E2AtanDown) := pow_two q11EdgeS003G027082E2AtanDown
  have hBridge8 : (q11EdgeS003G027082E2AtanDown ^ 2) = N3.frac (7605909251134411147225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082E2AtanDown ^ 2)) = N3.frac (-7605909251134411147225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7605909251134411147225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082E2AtanH2 = N3.frac (1218949358554188994051580444272132255580726762150437732125710855334408590893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_78c389d1f3a1e870
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082E2AtanH3 = N3.frac (143984293170856841702471312790132813310125846750799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dc1c45eeea0b1980
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7605909251134411147225 : Int) * (143984293170856841702471312790132813310125846750799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1095131467446269269928944748542055177543915676873241170512448432275382775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G027082E2AtanDown ^ 2)) * q11EdgeS003G027082E2AtanH3) = N3.frac (-1095131467446269269928944748542055177543915676873241170512448432275382775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1095131467446269269928944748542055177543915676873241170512448432275382775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1218949358554188994051580444272132255580726762150437732125710855334408590893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G027082E2AtanDown ^ 2)) * q11EdgeS003G027082E2AtanH3)) = N3.frac (1218949358554188994051580444272132255580726762150437732125710855334408590893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1218949358554188994051580444272132255580726762150437732125710855334408590893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1218949358554188994051580444272132255580726762150437732125710855334408590893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G027082E2AtanDown ^ 2)) * q11EdgeS003G027082E2AtanH3)) = q11EdgeS003G027082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082E2AtanDown ^ 2) 2 3 q11EdgeS003G027082E2AtanH3 q11EdgeS003G027082E2AtanH2 q11EdgeS003G027082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f00e7096574e4b1f : q11EdgeS003G027082E2AtanH1 = N3.frac (491558761657151896545979664908710530010713556957564225179131750580302747648513751671131877318904671) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G027082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082E2AtanH1_exact : hsum (-q11EdgeS003G027082E2AtanDown ^ 2) 1 5 = q11EdgeS003G027082E2AtanH1 := by
  have hBridge1 : q11EdgeS003G027082E2AtanDown = N3.frac (87211864165) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87211864165 : Int) * (87211864165 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7605909251134411147225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G027082E2AtanDown * q11EdgeS003G027082E2AtanDown) = N3.frac (7605909251134411147225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082E2AtanDown ^ 2) = (q11EdgeS003G027082E2AtanDown * q11EdgeS003G027082E2AtanDown) := pow_two q11EdgeS003G027082E2AtanDown
  have hBridge8 : (q11EdgeS003G027082E2AtanDown ^ 2) = N3.frac (7605909251134411147225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082E2AtanDown ^ 2)) = N3.frac (-7605909251134411147225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7605909251134411147225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082E2AtanH1 = N3.frac (491558761657151896545979664908710530010713556957564225179131750580302747648513751671131877318904671) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f00e7096574e4b1f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082E2AtanH2 = N3.frac (1218949358554188994051580444272132255580726762150437732125710855334408590893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_78c389d1f3a1e870
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7605909251134411147225 : Int) * (1218949358554188994051580444272132255580726762150437732125710855334408590893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-1854243640578332487270349216456008462511187706822564678634860826630009006814215384172364763444385 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G027082E2AtanDown ^ 2)) * q11EdgeS003G027082E2AtanH2) = N3.frac (-1854243640578332487270349216456008462511187706822564678634860826630009006814215384172364763444385) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-1854243640578332487270349216456008462511187706822564678634860826630009006814215384172364763444385 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (491558761657151896545979664908710530010713556957564225179131750580302747648513751671131877318904671 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G027082E2AtanDown ^ 2)) * q11EdgeS003G027082E2AtanH2)) = N3.frac (491558761657151896545979664908710530010713556957564225179131750580302747648513751671131877318904671) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (491558761657151896545979664908710530010713556957564225179131750580302747648513751671131877318904671 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (491558761657151896545979664908710530010713556957564225179131750580302747648513751671131877318904671 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G027082E2AtanDown ^ 2)) * q11EdgeS003G027082E2AtanH2)) = q11EdgeS003G027082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082E2AtanDown ^ 2) 1 4 q11EdgeS003G027082E2AtanH2 q11EdgeS003G027082E2AtanH1 q11EdgeS003G027082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_47bd1e8187d6d96d : q11EdgeS003G027082E2AtanH0 = N3.frac (1785760414181463345954217886389359357778074614201443063436198802180634307441225477586308794763366357474190184822104491721593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G027082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082E2AtanH0_exact : hsum (-q11EdgeS003G027082E2AtanDown ^ 2) 0 6 = q11EdgeS003G027082E2AtanH0 := by
  have hBridge1 : q11EdgeS003G027082E2AtanDown = N3.frac (87211864165) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87211864165 : Int) * (87211864165 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7605909251134411147225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G027082E2AtanDown * q11EdgeS003G027082E2AtanDown) = N3.frac (7605909251134411147225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G027082E2AtanDown ^ 2) = (q11EdgeS003G027082E2AtanDown * q11EdgeS003G027082E2AtanDown) := pow_two q11EdgeS003G027082E2AtanDown
  have hBridge8 : (q11EdgeS003G027082E2AtanDown ^ 2) = N3.frac (7605909251134411147225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G027082E2AtanDown ^ 2)) = N3.frac (-7605909251134411147225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7605909251134411147225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G027082E2AtanH0 = N3.frac (1785760414181463345954217886389359357778074614201443063436198802180634307441225477586308794763366357474190184822104491721593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_47bd1e8187d6d96d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G027082E2AtanH1 = N3.frac (491558761657151896545979664908710530010713556957564225179131750580302747648513751671131877318904671) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f00e7096574e4b1f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7605909251134411147225 : Int) * (491558761657151896545979664908710530010713556957564225179131750580302747648513751671131877318904671 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-3738751332764306677334099808727871132411500229208830955448131902034494616445470292035435059769159710890713355009521187975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G027082E2AtanDown ^ 2)) * q11EdgeS003G027082E2AtanH1) = N3.frac (-3738751332764306677334099808727871132411500229208830955448131902034494616445470292035435059769159710890713355009521187975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-3738751332764306677334099808727871132411500229208830955448131902034494616445470292035435059769159710890713355009521187975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1785760414181463345954217886389359357778074614201443063436198802180634307441225477586308794763366357474190184822104491721593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G027082E2AtanDown ^ 2)) * q11EdgeS003G027082E2AtanH1)) = N3.frac (1785760414181463345954217886389359357778074614201443063436198802180634307441225477586308794763366357474190184822104491721593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1785760414181463345954217886389359357778074614201443063436198802180634307441225477586308794763366357474190184822104491721593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1785760414181463345954217886389359357778074614201443063436198802180634307441225477586308794763366357474190184822104491721593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G027082E2AtanDown ^ 2)) * q11EdgeS003G027082E2AtanH1)) = q11EdgeS003G027082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G027082E2AtanDown ^ 2) 0 5 q11EdgeS003G027082E2AtanH1 q11EdgeS003G027082E2AtanH0 q11EdgeS003G027082E2AtanH1_exact hBridge33
theorem q11EdgeS003G027082E2AtanP0_exact : (q11EdgeS003G027082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G027082E2AtanP0 := by
  have hBridge1 : q11EdgeS003G027082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G027082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_be21480add3828aa : q11EdgeS003G027082E2AtanP1 = N3.frac (7605909251134411147225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G027082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082E2AtanP1_exact : (q11EdgeS003G027082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G027082E2AtanP1 := by
  have hBridge1 : q11EdgeS003G027082E2AtanP1 = N3.frac (7605909251134411147225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_be21480add3828aa
  have hBridge2 : q11EdgeS003G027082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G027082E2AtanDown = N3.frac (87211864165) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87211864165 : Int) * (87211864165 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7605909251134411147225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G027082E2AtanDown * q11EdgeS003G027082E2AtanDown) = N3.frac (7605909251134411147225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082E2AtanDown ^ 2) = (q11EdgeS003G027082E2AtanDown * q11EdgeS003G027082E2AtanDown) := pow_two q11EdgeS003G027082E2AtanDown
  have hBridge10 : (q11EdgeS003G027082E2AtanDown ^ 2) = N3.frac (7605909251134411147225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7605909251134411147225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7605909251134411147225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082E2AtanP0 * (q11EdgeS003G027082E2AtanDown ^ 2)) = N3.frac (7605909251134411147225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7605909251134411147225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7605909251134411147225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082E2AtanP0 * (q11EdgeS003G027082E2AtanDown ^ 2)) = q11EdgeS003G027082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082E2AtanDown ^ 2) 0 q11EdgeS003G027082E2AtanP0 q11EdgeS003G027082E2AtanP1 q11EdgeS003G027082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_99fcbe6eb7d466ef : q11EdgeS003G027082E2AtanP2 = N3.frac (57849855536492018977250367313448340625200625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G027082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082E2AtanP2_exact : (q11EdgeS003G027082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G027082E2AtanP2 := by
  have hBridge1 : q11EdgeS003G027082E2AtanP2 = N3.frac (57849855536492018977250367313448340625200625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_99fcbe6eb7d466ef
  have hBridge2 : q11EdgeS003G027082E2AtanP1 = N3.frac (7605909251134411147225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_be21480add3828aa
  have hBridge3 : q11EdgeS003G027082E2AtanDown = N3.frac (87211864165) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87211864165 : Int) * (87211864165 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7605909251134411147225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G027082E2AtanDown * q11EdgeS003G027082E2AtanDown) = N3.frac (7605909251134411147225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082E2AtanDown ^ 2) = (q11EdgeS003G027082E2AtanDown * q11EdgeS003G027082E2AtanDown) := pow_two q11EdgeS003G027082E2AtanDown
  have hBridge10 : (q11EdgeS003G027082E2AtanDown ^ 2) = N3.frac (7605909251134411147225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7605909251134411147225 : Int) * (7605909251134411147225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (57849855536492018977250367313448340625200625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082E2AtanP1 * (q11EdgeS003G027082E2AtanDown ^ 2)) = N3.frac (57849855536492018977250367313448340625200625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (57849855536492018977250367313448340625200625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (57849855536492018977250367313448340625200625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082E2AtanP1 * (q11EdgeS003G027082E2AtanDown ^ 2)) = q11EdgeS003G027082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082E2AtanDown ^ 2) 1 q11EdgeS003G027082E2AtanP1 q11EdgeS003G027082E2AtanP2 q11EdgeS003G027082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_33a92ce00b9697fd : q11EdgeS003G027082E2AtanP3 = N3.frac (440000751401793880676196537415293443718465790052687664752037015625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G027082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082E2AtanP3_exact : (q11EdgeS003G027082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G027082E2AtanP3 := by
  have hBridge1 : q11EdgeS003G027082E2AtanP3 = N3.frac (440000751401793880676196537415293443718465790052687664752037015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_33a92ce00b9697fd
  have hBridge2 : q11EdgeS003G027082E2AtanP2 = N3.frac (57849855536492018977250367313448340625200625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_99fcbe6eb7d466ef
  have hBridge3 : q11EdgeS003G027082E2AtanDown = N3.frac (87211864165) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87211864165 : Int) * (87211864165 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7605909251134411147225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G027082E2AtanDown * q11EdgeS003G027082E2AtanDown) = N3.frac (7605909251134411147225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082E2AtanDown ^ 2) = (q11EdgeS003G027082E2AtanDown * q11EdgeS003G027082E2AtanDown) := pow_two q11EdgeS003G027082E2AtanDown
  have hBridge10 : (q11EdgeS003G027082E2AtanDown ^ 2) = N3.frac (7605909251134411147225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (57849855536492018977250367313448340625200625 : Int) * (7605909251134411147225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (440000751401793880676196537415293443718465790052687664752037015625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082E2AtanP2 * (q11EdgeS003G027082E2AtanDown ^ 2)) = N3.frac (440000751401793880676196537415293443718465790052687664752037015625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (440000751401793880676196537415293443718465790052687664752037015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (440000751401793880676196537415293443718465790052687664752037015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082E2AtanP2 * (q11EdgeS003G027082E2AtanDown ^ 2)) = q11EdgeS003G027082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082E2AtanDown ^ 2) 2 q11EdgeS003G027082E2AtanP2 q11EdgeS003G027082E2AtanP3 q11EdgeS003G027082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_24455af0f3a1bfa0 : q11EdgeS003G027082E2AtanP4 = N3.frac (3346605785592996300806050521845820367801489020118980843509002700450546537300821500390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G027082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082E2AtanP4_exact : (q11EdgeS003G027082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G027082E2AtanP4 := by
  have hBridge1 : q11EdgeS003G027082E2AtanP4 = N3.frac (3346605785592996300806050521845820367801489020118980843509002700450546537300821500390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_24455af0f3a1bfa0
  have hBridge2 : q11EdgeS003G027082E2AtanP3 = N3.frac (440000751401793880676196537415293443718465790052687664752037015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_33a92ce00b9697fd
  have hBridge3 : q11EdgeS003G027082E2AtanDown = N3.frac (87211864165) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87211864165 : Int) * (87211864165 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7605909251134411147225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G027082E2AtanDown * q11EdgeS003G027082E2AtanDown) = N3.frac (7605909251134411147225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082E2AtanDown ^ 2) = (q11EdgeS003G027082E2AtanDown * q11EdgeS003G027082E2AtanDown) := pow_two q11EdgeS003G027082E2AtanDown
  have hBridge10 : (q11EdgeS003G027082E2AtanDown ^ 2) = N3.frac (7605909251134411147225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (440000751401793880676196537415293443718465790052687664752037015625 : Int) * (7605909251134411147225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3346605785592996300806050521845820367801489020118980843509002700450546537300821500390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082E2AtanP3 * (q11EdgeS003G027082E2AtanDown ^ 2)) = N3.frac (3346605785592996300806050521845820367801489020118980843509002700450546537300821500390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3346605785592996300806050521845820367801489020118980843509002700450546537300821500390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3346605785592996300806050521845820367801489020118980843509002700450546537300821500390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082E2AtanP3 * (q11EdgeS003G027082E2AtanDown ^ 2)) = q11EdgeS003G027082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082E2AtanDown ^ 2) 3 q11EdgeS003G027082E2AtanP3 q11EdgeS003G027082E2AtanP4 q11EdgeS003G027082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_99e58c91c48402c9 : q11EdgeS003G027082E2AtanP5 = N3.frac (25453979904541714208060895430597025174008174509905351108594340262314637023645515804177609473974324691884765625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G027082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082E2AtanP5_exact : (q11EdgeS003G027082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G027082E2AtanP5 := by
  have hBridge1 : q11EdgeS003G027082E2AtanP5 = N3.frac (25453979904541714208060895430597025174008174509905351108594340262314637023645515804177609473974324691884765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_99e58c91c48402c9
  have hBridge2 : q11EdgeS003G027082E2AtanP4 = N3.frac (3346605785592996300806050521845820367801489020118980843509002700450546537300821500390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_24455af0f3a1bfa0
  have hBridge3 : q11EdgeS003G027082E2AtanDown = N3.frac (87211864165) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87211864165 : Int) * (87211864165 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7605909251134411147225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G027082E2AtanDown * q11EdgeS003G027082E2AtanDown) = N3.frac (7605909251134411147225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082E2AtanDown ^ 2) = (q11EdgeS003G027082E2AtanDown * q11EdgeS003G027082E2AtanDown) := pow_two q11EdgeS003G027082E2AtanDown
  have hBridge10 : (q11EdgeS003G027082E2AtanDown ^ 2) = N3.frac (7605909251134411147225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3346605785592996300806050521845820367801489020118980843509002700450546537300821500390625 : Int) * (7605909251134411147225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (25453979904541714208060895430597025174008174509905351108594340262314637023645515804177609473974324691884765625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082E2AtanP4 * (q11EdgeS003G027082E2AtanDown ^ 2)) = N3.frac (25453979904541714208060895430597025174008174509905351108594340262314637023645515804177609473974324691884765625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25453979904541714208060895430597025174008174509905351108594340262314637023645515804177609473974324691884765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (25453979904541714208060895430597025174008174509905351108594340262314637023645515804177609473974324691884765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082E2AtanP4 * (q11EdgeS003G027082E2AtanDown ^ 2)) = q11EdgeS003G027082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082E2AtanDown ^ 2) 4 q11EdgeS003G027082E2AtanP4 q11EdgeS003G027082E2AtanP5 q11EdgeS003G027082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0de03505e2fdb3bc : q11EdgeS003G027082E2AtanP6 = N3.frac (193600661234143219650900051121495089521555965774822145118665178576053255242652252195918837576132940847538981255185172870156494140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G027082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082E2AtanP6_exact : (q11EdgeS003G027082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G027082E2AtanP6 := by
  have hBridge1 : q11EdgeS003G027082E2AtanP6 = N3.frac (193600661234143219650900051121495089521555965774822145118665178576053255242652252195918837576132940847538981255185172870156494140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0de03505e2fdb3bc
  have hBridge2 : q11EdgeS003G027082E2AtanP5 = N3.frac (25453979904541714208060895430597025174008174509905351108594340262314637023645515804177609473974324691884765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_99e58c91c48402c9
  have hBridge3 : q11EdgeS003G027082E2AtanDown = N3.frac (87211864165) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87211864165 : Int) * (87211864165 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7605909251134411147225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G027082E2AtanDown * q11EdgeS003G027082E2AtanDown) = N3.frac (7605909251134411147225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G027082E2AtanDown ^ 2) = (q11EdgeS003G027082E2AtanDown * q11EdgeS003G027082E2AtanDown) := pow_two q11EdgeS003G027082E2AtanDown
  have hBridge10 : (q11EdgeS003G027082E2AtanDown ^ 2) = N3.frac (7605909251134411147225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25453979904541714208060895430597025174008174509905351108594340262314637023645515804177609473974324691884765625 : Int) * (7605909251134411147225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (193600661234143219650900051121495089521555965774822145118665178576053255242652252195918837576132940847538981255185172870156494140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G027082E2AtanP5 * (q11EdgeS003G027082E2AtanDown ^ 2)) = N3.frac (193600661234143219650900051121495089521555965774822145118665178576053255242652252195918837576132940847538981255185172870156494140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (193600661234143219650900051121495089521555965774822145118665178576053255242652252195918837576132940847538981255185172870156494140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (193600661234143219650900051121495089521555965774822145118665178576053255242652252195918837576132940847538981255185172870156494140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G027082E2AtanP5 * (q11EdgeS003G027082E2AtanDown ^ 2)) = q11EdgeS003G027082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G027082E2AtanDown ^ 2) 5 q11EdgeS003G027082E2AtanP5 q11EdgeS003G027082E2AtanP6 q11EdgeS003G027082E2AtanP5_exact hBridge19
def q11EdgeS003G027082E2AtanSeries : QI := ⟨((2447607451168304989785442453435525302991438546448656933671288143690876600695003463324781147541308697009171200136271464343358112752454974639164320662083745809735 : Rat) / (9009 * 2 ^ 520)), ((2447607451196452224079792978951751149609459243245669523215421935249532158146537522371129003184565853421799454708232429249587233809150673398109137565396883536569 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS003G027082E2AtanShifted : QI := ⟨((10655526304223621967211976946721108255999060593197762304465455082390719638214449774141831816584265921506010578870781849355732478641562105885626063479599305929543562902246575859 : Rat) / (4295825958251953125 * 2 ^ 520)), ((10655526304237043614438917581723379993135499281927274864971953401476866506285124393672628408778285190542978011118573371834372249288305224307167769993127109993763867253308076301 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G027082E2AtanPositive : QI := ⟨((10655526304223621967211976946721108255999060593197762304465455082390719638214449774141831816584265921506010578870781849355732478641562105885626063479599305929543562902246575859 : Rat) / (4295825958251953125 * 2 ^ 520)), ((10655526304237043614438917581723379993135499281927274864971953401476866506285124393672628408778285190542978011118573371834372249288305224307167769993127109993763867253308076301 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G027082E2AtanValue : QI := ⟨((794566606423 : Rat) / 1099511627776), ((794566606425 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_2008b50d4f79e432 : q11EdgeS003G027082E2AtanSeries.lo = N3.frac (2447607451168304989785442453435525302991438546448656933671288143690876600695003463324781147541308697009171200136271464343358112752454974639164320662083745809735) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G027082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_94c782282864ac51 : q11EdgeS003G027082E2AtanSeries.hi = N3.frac (2447607451196452224079792978951751149609459243245669523215421935249532158146537522371129003184565853421799454708232429249587233809150673398109137565396883536569) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G027082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082E2AtanSeries_exact : atser q11EdgeS003G027082E2AtanRatio = q11EdgeS003G027082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G027082E2AtanRatio q11EdgeS003G027082E2AtanDown q11EdgeS003G027082E2AtanUp q11EdgeS003G027082E2AtanH0 q11EdgeS003G027082E2AtanP6 q11EdgeS003G027082E2AtanSeries
    q11EdgeS003G027082E2AtanDown_exact q11EdgeS003G027082E2AtanUp_exact q11EdgeS003G027082E2AtanH0_exact q11EdgeS003G027082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082E2AtanDown = N3.frac (87211864165) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G027082E2AtanUp = N3.frac (43605932083) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G027082E2AtanH0 = N3.frac (1785760414181463345954217886389359357778074614201443063436198802180634307441225477586308794763366357474190184822104491721593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_47bd1e8187d6d96d
  have hBridge7 : q11EdgeS003G027082E2AtanP6 = N3.frac (193600661234143219650900051121495089521555965774822145118665178576053255242652252195918837576132940847538981255185172870156494140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0de03505e2fdb3bc
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (87211864165 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 87211864165 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G027082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (87211864165 : Int) * (1785760414181463345954217886389359357778074614201443063436198802180634307441225477586308794763366357474190184822104491721593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (155739494672827920988285652616602210611913079468971032395379248079713185014103005072394414672647570086169906892081621621459935713414845 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G027082E2AtanDown * q11EdgeS003G027082E2AtanH0) = N3.frac (155739494672827920988285652616602210611913079468971032395379248079713185014103005072394414672647570086169906892081621621459935713414845) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (87211864165 : Int) * (193600661234143219650900051121495089521555965774822145118665178576053255242652252195918837576132940847538981255185172870156494140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (16884274569806279732350053978399385659068453726599177897122945360090224618028262332841796630054403883177549607769690498274131349284805908203125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G027082E2AtanDown * q11EdgeS003G027082E2AtanP6) = N3.frac (16884274569806279732350053978399385659068453726599177897122945360090224618028262332841796630054403883177549607769690498274131349284805908203125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (16884274569806279732350053978399385659068453726599177897122945360090224618028262332841796630054403883177549607769690498274131349284805908203125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (16884274569806279732350053978399385659068453726599177897122945360090224618028262332841796630054403883177549607769690498274131349284805908203125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G027082E2AtanDown * q11EdgeS003G027082E2AtanP6) / (13 : Rat)) = N3.frac (16884274569806279732350053978399385659068453726599177897122945360090224618028262332841796630054403883177549607769690498274131349284805908203125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((155739494672827920988285652616602210611913079468971032395379248079713185014103005072394414672647570086169906892081621621459935713414845 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (16884274569806279732350053978399385659068453726599177897122945360090224618028262332841796630054403883177549607769690498274131349284805908203125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2447607451168304989785442453435525302991438546448656933671288143690876600695003463324781147541308697009171200136271464343358112752454974639164320662083745809735 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G027082E2AtanDown * q11EdgeS003G027082E2AtanH0) - ((q11EdgeS003G027082E2AtanDown * q11EdgeS003G027082E2AtanP6) / (13 : Rat))) = N3.frac (2447607451168304989785442453435525302991438546448656933671288143690876600695003463324781147541308697009171200136271464343358112752454974639164320662083745809735) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((155739494672827920988285652616602210611913079468971032395379248079713185014103005072394414672647570086169906892081621621459935713414845 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (16884274569806279732350053978399385659068453726599177897122945360090224618028262332841796630054403883177549607769690498274131349284805908203125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2447607451168328391389996204939234340166252607997180402548153210151442013097272548376101734712902015739300455540053548427114481543485582585214429403072515340985 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G027082E2AtanDown * q11EdgeS003G027082E2AtanH0) + ((q11EdgeS003G027082E2AtanDown * q11EdgeS003G027082E2AtanP6) / (13 : Rat))) = N3.frac (2447607451168328391389996204939234340166252607997180402548153210151442013097272548376101734712902015739300455540053548427114481543485582585214429403072515340985) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((43605932083 : Int) * 1099511627776 - (87211864165 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G027082E2AtanUp - q11EdgeS003G027082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((2447607451168328391389996204939234340166252607997180402548153210151442013097272548376101734712902015739300455540053548427114481543485582585214429403072515340985 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2447607451196452224079792978951751149609459243245669523215421935249532158146537522371129003184565853421799454708232429249587233809150673398109137565396883536569 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G027082E2AtanDown * q11EdgeS003G027082E2AtanH0) + ((q11EdgeS003G027082E2AtanDown * q11EdgeS003G027082E2AtanP6) / (13 : Rat))) + (q11EdgeS003G027082E2AtanUp - q11EdgeS003G027082E2AtanDown)) = N3.frac (2447607451196452224079792978951751149609459243245669523215421935249532158146537522371129003184565853421799454708232429249587233809150673398109137565396883536569) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G027082E2AtanSeries.lo = N3.frac (2447607451168304989785442453435525302991438546448656933671288143690876600695003463324781147541308697009171200136271464343358112752454974639164320662083745809735) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2008b50d4f79e432
  have hBridge52 : q11EdgeS003G027082E2AtanSeries.hi = N3.frac (2447607451196452224079792978951751149609459243245669523215421935249532158146537522371129003184565853421799454708232429249587233809150673398109137565396883536569) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_94c782282864ac51
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (2447607451168304989785442453435525302991438546448656933671288143690876600695003463324781147541308697009171200136271464343358112752454974639164320662083745809735 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2447607451168304989785442453435525302991438546448656933671288143690876600695003463324781147541308697009171200136271464343358112752454974639164320662083745809735 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G027082E2AtanDown * q11EdgeS003G027082E2AtanH0) - ((q11EdgeS003G027082E2AtanDown * q11EdgeS003G027082E2AtanP6) / (13 : Rat))) = q11EdgeS003G027082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (2447607451196452224079792978951751149609459243245669523215421935249532158146537522371129003184565853421799454708232429249587233809150673398109137565396883536569 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2447607451196452224079792978951751149609459243245669523215421935249532158146537522371129003184565853421799454708232429249587233809150673398109137565396883536569 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G027082E2AtanDown * q11EdgeS003G027082E2AtanH0) + ((q11EdgeS003G027082E2AtanDown * q11EdgeS003G027082E2AtanP6) / (13 : Rat))) + (q11EdgeS003G027082E2AtanUp - q11EdgeS003G027082E2AtanDown)) = q11EdgeS003G027082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d7200a4f18a52643 : q11EdgeS003G027082E2AtanShifted.lo = N3.frac (10655526304223621967211976946721108255999060593197762304465455082390719638214449774141831816584265921506010578870781849355732478641562105885626063479599305929543562902246575859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G027082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bf0aec750298f610 : q11EdgeS003G027082E2AtanShifted.hi = N3.frac (10655526304237043614438917581723379993135499281927274864971953401476866506285124393672628408778285190542978011118573371834372249288305224307167769993127109993763867253308076301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G027082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082E2AtanShifted_exact : atanS q11EdgeS003G027082E2AtanReduced = q11EdgeS003G027082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G027082E2AtanReduced q11EdgeS003G027082E2AtanRatio q11EdgeS003G027082E2AtanIndex q11EdgeS003G027082E2AtanSeries q11EdgeS003G027082E2AtanShifted
    q11EdgeS003G027082E2AtanIndex_exact q11EdgeS003G027082E2AtanRatio_exact q11EdgeS003G027082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G027082E2AtanSeries.lo = N3.frac (2447607451168304989785442453435525302991438546448656933671288143690876600695003463324781147541308697009171200136271464343358112752454974639164320662083745809735) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2008b50d4f79e432
  have hBridge9 : q11EdgeS003G027082E2AtanSeries.hi = N3.frac (2447607451196452224079792978951751149609459243245669523215421935249532158146537522371129003184565853421799454708232429249587233809150673398109137565396883536569) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_94c782282864ac51
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (2447607451168304989785442453435525302991438546448656933671288143690876600695003463324781147541308697009171200136271464343358112752454974639164320662083745809735 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (10655526304223621967211976946721108255999060593197762304465455082390719638214449774141831816584265921506010578870781849355732478641562105885626063479599305929543562902246575859 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS003G027082E2AtanSeries.lo) = N3.frac (10655526304223621967211976946721108255999060593197762304465455082390719638214449774141831816584265921506010578870781849355732478641562105885626063479599305929543562902246575859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (2447607451196452224079792978951751149609459243245669523215421935249532158146537522371129003184565853421799454708232429249587233809150673398109137565396883536569 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (10655526304237043614438917581723379993135499281927274864971953401476866506285124393672628408778285190542978011118573371834372249288305224307167769993127109993763867253308076301 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS003G027082E2AtanSeries.hi) = N3.frac (10655526304237043614438917581723379993135499281927274864971953401476866506285124393672628408778285190542978011118573371834372249288305224307167769993127109993763867253308076301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G027082E2AtanShifted.lo = N3.frac (10655526304223621967211976946721108255999060593197762304465455082390719638214449774141831816584265921506010578870781849355732478641562105885626063479599305929543562902246575859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d7200a4f18a52643
  have hBridge21 : q11EdgeS003G027082E2AtanShifted.hi = N3.frac (10655526304237043614438917581723379993135499281927274864971953401476866506285124393672628408778285190542978011118573371834372249288305224307167769993127109993763867253308076301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bf0aec750298f610
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (10655526304223621967211976946721108255999060593197762304465455082390719638214449774141831816584265921506010578870781849355732478641562105885626063479599305929543562902246575859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10655526304223621967211976946721108255999060593197762304465455082390719638214449774141831816584265921506010578870781849355732478641562105885626063479599305929543562902246575859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS003G027082E2AtanSeries.lo) = q11EdgeS003G027082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (10655526304237043614438917581723379993135499281927274864971953401476866506285124393672628408778285190542978011118573371834372249288305224307167769993127109993763867253308076301 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10655526304237043614438917581723379993135499281927274864971953401476866506285124393672628408778285190542978011118573371834372249288305224307167769993127109993763867253308076301 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS003G027082E2AtanSeries.hi) = q11EdgeS003G027082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G027082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_4576fb86ca6d6a8f : q11EdgeS003G027082E2AtanPositive.lo = N3.frac (10655526304223621967211976946721108255999060593197762304465455082390719638214449774141831816584265921506010578870781849355732478641562105885626063479599305929543562902246575859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G027082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_105b0a086718cda2 : q11EdgeS003G027082E2AtanPositive.hi = N3.frac (10655526304237043614438917581723379993135499281927274864971953401476866506285124393672628408778285190542978011118573371834372249288305224307167769993127109993763867253308076301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G027082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G027082E2AtanPositive_exact : atanP q11EdgeS003G027082E2AtanMagnitude = q11EdgeS003G027082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G027082E2AtanMagnitude q11EdgeS003G027082E2AtanReduced q11EdgeS003G027082E2AtanShifted q11EdgeS003G027082E2AtanPositive
    q11EdgeS003G027082E2AtanReduced_exact q11EdgeS003G027082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082E2AtanMagnitude = N3.frac (338580087203927) (383975750000000) := rfl
  have hInt5 : 0 < (383975750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 383975749999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (338580087203927 : Int) * 1 ≤ (1 : Int) * 383975750000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45395662796073 rfl
  have hBridge8 : q11EdgeS003G027082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G027082E2AtanShifted.lo = N3.frac (10655526304223621967211976946721108255999060593197762304465455082390719638214449774141831816584265921506010578870781849355732478641562105885626063479599305929543562902246575859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d7200a4f18a52643
  have hBridge10 : q11EdgeS003G027082E2AtanShifted.hi = N3.frac (10655526304237043614438917581723379993135499281927274864971953401476866506285124393672628408778285190542978011118573371834372249288305224307167769993127109993763867253308076301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bf0aec750298f610
  have hBridge11 : q11EdgeS003G027082E2AtanPositive.lo = N3.frac (10655526304223621967211976946721108255999060593197762304465455082390719638214449774141831816584265921506010578870781849355732478641562105885626063479599305929543562902246575859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4576fb86ca6d6a8f
  have hBridge12 : q11EdgeS003G027082E2AtanPositive.hi = N3.frac (10655526304237043614438917581723379993135499281927274864971953401476866506285124393672628408778285190542978011118573371834372249288305224307167769993127109993763867253308076301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_105b0a086718cda2
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (10655526304223621967211976946721108255999060593197762304465455082390719638214449774141831816584265921506010578870781849355732478641562105885626063479599305929543562902246575859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10655526304223621967211976946721108255999060593197762304465455082390719638214449774141831816584265921506010578870781849355732478641562105885626063479599305929543562902246575859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS003G027082E2AtanShifted.lo = q11EdgeS003G027082E2AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (10655526304237043614438917581723379993135499281927274864971953401476866506285124393672628408778285190542978011118573371834372249288305224307167769993127109993763867253308076301 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10655526304237043614438917581723379993135499281927274864971953401476866506285124393672628408778285190542978011118573371834372249288305224307167769993127109993763867253308076301 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS003G027082E2AtanShifted.hi = q11EdgeS003G027082E2AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS003G027082E2AtanValue_exact : atanI q11EdgeS003G027082E2AtanArgument = q11EdgeS003G027082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G027082E2AtanArgument q11EdgeS003G027082E2AtanMagnitude q11EdgeS003G027082E2AtanPositive q11EdgeS003G027082E2AtanValue
    q11EdgeS003G027082E2AtanMagnitude_exact q11EdgeS003G027082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082E2AtanArgument = N3.frac (338580087203927) (383975750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (383975750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 383975749999999 rfl
  have hInt7 : (0 : Int) * 383975750000000 ≤ (338580087203927 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 338580087203927 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G027082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G027082E2AtanPositive.lo = N3.frac (10655526304223621967211976946721108255999060593197762304465455082390719638214449774141831816584265921506010578870781849355732478641562105885626063479599305929543562902246575859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4576fb86ca6d6a8f
  have hBridge10 : q11EdgeS003G027082E2AtanPositive.hi = N3.frac (10655526304237043614438917581723379993135499281927274864971953401476866506285124393672628408778285190542978011118573371834372249288305224307167769993127109993763867253308076301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_105b0a086718cda2
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (794566606423 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (10655526304223621967211976946721108255999060593197762304465455082390719638214449774141831816584265921506010578870781849355732478641562105885626063479599305929543562902246575859 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7928530140666880714609420264573750224517531667353413411960485563359919270167122532833814728870416020766989392689145204308201821553614837848646086936306399351779390051355459584 rfl
  have hInt13 : (10655526304223621967211976946721108255999060593197762304465455082390719638214449774141831816584265921506010578870781849355732478641562105885626063479599305929543562902246575859 : Int) * 1099511627776 < ((794566606423 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6816457852601290338864992724786170156642332429047571932267000404229115415737733999637875402011619255119179675963449135552817310557325915160072265590037792648220609948644540415 rfl
  have hBridge14 : (rdn q11EdgeS003G027082E2AtanPositive.lo) = N3.frac (794566606423) 1099511627776 := root129_rdn_cert (794566606423 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((794566606425 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (10655526304237043614438917581723379993135499281927274864971953401476866506285124393672628408778285190542978011118573371834372249288305224307167769993127109993763867253308076301 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7940799337327443733001886431978721491967008344490085911950191279962656115017908445561906308734118094349071785619059278579013098038327557001745345295617484657545094519718936575 rfl
  have hInt17 : (10655526304237043614438917581723379993135499281927274864971953401476866506285124393672628408778285190542978011118573371834372249288305224307167769993127109993763867253308076301 : Int) * 1099511627776 ≤ (794566606425 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6804188655940727320472526557381198889192855751910899432277294687626378570886948086909783822147917181537097283033535061282006034072613196006973007230726707342454905480281063424 rfl
  have hBridge18 : (rup q11EdgeS003G027082E2AtanPositive.hi) = N3.frac (794566606425) 1099511627776 := root129_rup_cert (794566606425 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G027082E2AtanValue.lo = N3.frac (794566606423) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G027082E2AtanValue.hi = N3.frac (794566606425) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (794566606423 : Int) * 1099511627776 = (794566606423 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G027082E2AtanPositive.lo) = q11EdgeS003G027082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (794566606425 : Int) * 1099511627776 = (794566606425 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G027082E2AtanPositive.hi) = q11EdgeS003G027082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G027082E2 : EV := ⟨⟨((-317115650457 : Rat) / 1099511627776), ((-158557825227 : Rat) / 549755813888)⟩, ⟨((-750196500109 : Rat) / 1099511627776), ((-187549125027 : Rat) / 274877906944)⟩, ⟨((794566606423 : Rat) / 1099511627776), ((794566606425 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G027082E2AtU_exact : edge q11EdgeS003G027082E2U q11EdgeS003G027082Y = q11EdgeS003G027082E2 := by
  refine q11Edge082_exact q11EdgeS003G027082E2U q11EdgeS003G027082Y q11EdgeS003G027082E2LogArgument q11EdgeS003G027082E2AtanArgument q11EdgeS003G027082E2LogValue q11EdgeS003G027082E2AtanValue q11EdgeS003G027082E2
    q11EdgeS003G027082E2LogArgument_exact q11EdgeS003G027082E2AtanArgument_exact q11EdgeS003G027082E2LogValue_exact q11EdgeS003G027082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G027082E2U = N3.frac (42999671074898729) (128627722502605000) := rfl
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
  have hInt17 : 0 < (128627722502605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 128627722502604999 rfl
  have hInt18 : (0 : Int) * 128627722502605000 ≤ (42999671074898729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42999671074898729 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G027082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (25725544500521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25725544500520 rfl
  have hInt22 : (0 : Int) * 25725544500521 ≤ (9752984050000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9752984050000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G027082E2LogValue.lo = N3.frac (-750196500109) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G027082E2LogValue.hi = N3.frac (-187549125027) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-750196500109 : Int) * (1099511627776 : Int) = (-750196500109 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082E2LogValue.lo) = N3.frac (-750196500109) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-187549125027 : Int) * (274877906944 : Int) = (-187549125027 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082E2LogValue.hi) = N3.frac (-187549125027) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G027082E2AtanValue.lo = N3.frac (794566606423) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G027082E2AtanValue.hi = N3.frac (794566606425) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-750196500109 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1849708127885 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082E2LogValue.lo) - (1 : Rat)) = N3.frac (-1849708127885) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (28285535309191769590071296000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (42999671074898729 : Int) * (-1849708127885 : Int) * (28285535309191769590071296000 : Int) = (-15907368216724342726911191633 : Int) * 128627722502605000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G027082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082E2LogValue.lo) - (1 : Rat))) = N3.frac (-15907368216724342726911191633) (28285535309191769590071296000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (25725544500521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1767845956824485599379456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9752984050000 : Int) * (794566606423 : Int) * (1767845956824485599379456 : Int) = (484337214944134159571875 : Int) * 25725544500521 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G027082Y * q11EdgeS003G027082E2AtanValue.lo) = N3.frac (484337214944134159571875) (1767845956824485599379456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (28285535309191769590071296000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1767845956824485599379456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (28285535309191769590071296000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-15907368216724342726911191633 : Int) * 1767845956824485599379456 + (484337214944134159571875 : Int) * 28285535309191769590071296000) * (28285535309191769590071296000 : Int) = (-8157972777618196173761191633 : Int) * 28285535309191769590071296000 * 1767845956824485599379456 := rfl
  have hBridge57 : ((q11EdgeS003G027082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082E2AtanValue.lo)) = N3.frac (-8157972777618196173761191633) (28285535309191769590071296000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-187549125027 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-462427031971 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082E2LogValue.hi) - (1 : Rat)) = N3.frac (-462427031971) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (128627722502605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (35356919136489711987589120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (42999671074898729 : Int) * (-462427031971 : Int) * (35356919136489711987589120000 : Int) = (-19884210270894678490870264859 : Int) * 128627722502605000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS003G027082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082E2LogValue.hi) - (1 : Rat))) = N3.frac (-19884210270894678490870264859) (35356919136489711987589120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (25725544500521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1767845956824485599379456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (9752984050000 : Int) * (794566606425 : Int) * (1767845956824485599379456 : Int) = (484337214945353282578125 : Int) * 25725544500521 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G027082Y * q11EdgeS003G027082E2AtanValue.hi) = N3.frac (484337214945353282578125) (1767845956824485599379456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (35356919136489711987589120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1767845956824485599379456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (35356919136489711987589120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-19884210270894678490870264859 : Int) * 1767845956824485599379456 + (484337214945353282578125 : Int) * 35356919136489711987589120000) * (35356919136489711987589120000 : Int) = (-10197465971987612839307764859 : Int) * 35356919136489711987589120000 * 1767845956824485599379456 := rfl
  have hBridge77 : ((q11EdgeS003G027082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082E2AtanValue.hi)) = N3.frac (-10197465971987612839307764859) (35356919136489711987589120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (28285535309191769590071296000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-317115650457 : Int) * 28285535309191769590071296000 ≤ (-8157972777618196173761191633 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27509689257268527347680673792 rfl
  have hInt80 : (-8157972777618196173761191633 : Int) * 1099511627776 < ((-317115650457 : Int)+1) * 28285535309191769590071296000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 775846051923242242390622207 rfl
  have hBridge81 : (rdn ((q11EdgeS003G027082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082E2AtanValue.lo))) = N3.frac (-317115650457) 1099511627776 := root129_rdn_cert (-317115650457 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (35356919136489711987589120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-317115650454 : Int)-1) * 35356919136489711987589120000 < (-10197465971987612839307764859 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2301731304177018925708476415 rfl
  have hInt84 : (-10197465971987612839307764859 : Int) * 1099511627776 ≤ (-317115650454 : Int) * 35356919136489711987589120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33055187832312693061880643584 rfl
  have hBridge85 : (rup ((q11EdgeS003G027082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082E2AtanValue.hi))) = N3.frac (-317115650454) 1099511627776 := root129_rup_cert (-317115650454 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G027082E2.g.lo = N3.frac (-317115650457) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-317115650457 : Int) * 1099511627776 = (-317115650457 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G027082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082E2AtanValue.lo))) = q11EdgeS003G027082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G027082E2.g.hi = N3.frac (-158557825227) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-317115650454 : Int) * 549755813888 = (-158557825227 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G027082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G027082Y * q11EdgeS003G027082E2AtanValue.hi))) = q11EdgeS003G027082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G027082E2.l.lo = N3.frac (-750196500109) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-750196500109 : Int) * 1099511627776 = (-750196500109 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082E2LogValue.lo) = q11EdgeS003G027082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G027082E2.l.hi = N3.frac (-187549125027) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-187549125027 : Int) * 274877906944 = (-187549125027 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G027082E2LogValue.hi) = q11EdgeS003G027082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G027082E2.a.lo = N3.frac (794566606423) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (794566606423 : Int) * 1099511627776 = (794566606423 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G027082E2AtanValue.lo = q11EdgeS003G027082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G027082E2.a.hi = N3.frac (794566606425) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (794566606425 : Int) * 1099511627776 = (794566606425 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G027082E2AtanValue.hi = q11EdgeS003G027082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G027082E2_exact : edge (q11EdgeS003G027082X - 2) q11EdgeS003G027082Y = q11EdgeS003G027082E2 := by
  rw [q11EdgeS003G027082E2U_exact]
  exact q11EdgeS003G027082E2AtU_exact

end Li2Lean.P0.Q11Data
end
